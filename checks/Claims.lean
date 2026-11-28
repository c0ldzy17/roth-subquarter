import R3
import Lean.Util.CollectAxioms

open Filter

example : ∀ s : ℝ, s < 1/4 → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N : ℕ in atTop, (rothNumberNat N : ℝ) ≤ N * Real.exp (-c * (Real.log N)^s) :=
  R3.CheckedQuarter.all_subquarter

example : ∀ s : ℝ, s < 1/4 → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Ico 1 (N+1) →
      (∀ a d : ℕ, 0 < d → a ∈ A → a+d ∈ A → a+2*d ∉ A) →
      (A.card : ℝ) ≤ N * Real.exp (-c * (Real.log N)^s) :=
  R3.CheckedQuarter.sets_subquarter

#print axioms R3.CheckedQuarter.all_subquarter
#print axioms R3.CheckedQuarter.sets_subquarter

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := env.header.moduleNames.filter fun m => `R3 |>.isPrefixOf m
  let names := (env.constants.toList.map Prod.fst).filter fun n =>
    match env.getModuleIdxFor? n with
    | some idx => `R3 |>.isPrefixOf env.header.moduleNames[idx.toNat]!
    | none => false
  if names.isEmpty then throwError "No project declarations were loaded"
  for name in names do
    let extra := (← Lean.collectAxioms name).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do throwError "{name} depends on unapproved axioms {extra}"
  logInfo m!"Audited project modules: {String.intercalate " " (modules.toList.map toString)}"
  logInfo m!"Audited project declarations: {names.length}"
