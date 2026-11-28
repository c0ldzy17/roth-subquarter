#!/usr/bin/env python3
"""Build the proof, audit the two theorem statements and replay every project module."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
THEOREMS = ("R3.CheckedQuarter.all_subquarter", "R3.CheckedQuarter.sets_subquarter")
REPLAY_DRIVER = """import LeanChecker

open Lean in
unsafe def replayProject (modules : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  for mod in modules do
    replayFromImports mod
    IO.println s!"Replayed {mod}"
"""


def captured(command):
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout or f"Command failed: {command}")
    return result.stdout


def sources():
    return [ROOT / "R3.lean", *sorted((ROOT / "R3").rglob("*.lean"))]


def proof_digest():
    """Hash the sorted sha256sum-style list of source, verifier and toolchain inputs."""
    inputs = sources() + [ROOT / path for path in ("checks/Claims.lean", "verify.py",
                                                    "lean-toolchain", "lakefile.toml",
                                                    "lake-manifest.json")]
    digest = hashlib.sha256()
    for path in sorted(inputs):
        file_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        digest.update(f"{file_hash}  {path.relative_to(ROOT).as_posix()}\n".encode())
    return digest.hexdigest()


def audit(modules):
    output = captured(["lake", "env", "lean", "checks/Claims.lean"])
    imported = re.findall(r"^Audited project modules: (.+)$", output, re.M)
    counts = re.findall(r"^Audited project declarations: (\d+)$", output, re.M)
    if len(imported) != 1 or sorted(imported[0].split()) != modules or len(counts) != 1:
        raise SystemExit(f"Project audit did not cover the expected modules.\n{output}")
    axioms = {}
    for theorem in THEOREMS:
        matches = re.findall(rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$",
                             output, re.M)
        if len(matches) != 1:
            raise SystemExit(f"Missing axiom report for {theorem}.\n{output}")
        axioms[theorem] = sorted(matches[0].split(", "))
    return int(counts[0]), axioms


def replay(modules):
    # Batching bounds the lifetime of the environments held by each Lean process.
    batches = [modules[i:i+10] for i in range(0, len(modules), 10)]
    with tempfile.TemporaryDirectory(prefix="roth-replay-") as temp:
        def check_batch(names):
            driver = Path(temp) / (names[0].replace(".", "_") + ".lean")
            lean_names = ", ".join("`" + name for name in names)
            driver.write_text(REPLAY_DRIVER + f"\n#eval replayProject [{lean_names}]\n",
                              encoding="utf-8")
            output = captured(["lake", "env", "lean", "-R", temp, str(driver)])
            if re.findall(r"^Replayed (.+)$", output, re.M) != names:
                raise SystemExit(f"Kernel replay was incomplete.\n{output}")
            return len(names)

        with ThreadPoolExecutor(max_workers=2) as pool:
            checked = 0
            for count in pool.map(check_batch, batches):
                checked += count
                print(f"Kernel replay: {checked}/{len(modules)} modules", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, help="write the successful run as JSON")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    before = proof_digest()
    expected = (ROOT / "lean-toolchain").read_text().strip().rsplit(":v", 1)[1]
    compiler = captured(["lake", "env", "lean", "--version"]).strip()
    if not re.search(r"\bversion " + re.escape(expected) + r"[,)]", compiler):
        raise SystemExit(f"Expected Lean {expected}, got {compiler}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "mathlib")
    modules = sorted(".".join(path.relative_to(ROOT).with_suffix("").parts) for path in sources())

    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    count, axioms = audit(modules)
    print(f"Checked both public claims and audited {count} project declarations.", flush=True)
    replay(modules)
    if proof_digest() != before:
        raise SystemExit("Verification inputs changed during the run.")
    receipt = {
        "status": "passed",
        "completed_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "compiler": compiler,
        "mathlib_revision": mathlib,
        "proof_inputs_sha256": before,
        "theorem_axioms": axioms,
        "audited_project_declarations": count,
        "replayed_project_modules": len(modules),
        "kernel_checker": "LeanChecker.replayFromImports",
    }
    result = json.dumps(receipt, indent=2) + "\n"
    if args.receipt:
        # Replace atomically so a partial write cannot masquerade as a successful run.
        with tempfile.NamedTemporaryFile(mode="w", dir=args.receipt.parent, delete=False) as f:
            f.write(result)
            temporary = f.name
        os.replace(temporary, args.receipt)
    print(result, end="")


if __name__ == "__main__":
    main()
