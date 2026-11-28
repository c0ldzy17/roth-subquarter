# A Lean-verified upper bound for Roth’s theorem

Let $r_3(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no three terms $a,a+d,a+2d$ with $d>0$. For every fixed real $s<1/4$, there are constants $c_s>0$ and $N_s$ such that, for all $N\ge N_s$,

$$
r_3(N)\le N\exp\!\left(-c_s(\log N)^s\right).
$$

For example, one can take $s=0.2499$. Both $c_s$ and $N_s$ may depend on $s$. Reaching the exact exponent $s=1/4$ remains a separate problem.

[Research paper and proof (PDF)](paper/roth-subquarter.pdf) · [Theorems in Lean](R3/CheckedQuarter.lean) · [Verification record](VERIFICATION.json)

## Proof idea

Embed a progression-free set $A$ in the cyclic group of order $2N+1$. The proof searches for smaller regions where $A$ has higher relative density. These regions are Bohr sets, defined by finitely many frequency constraints. Since no two distinct elements of $A$ have a midpoint in $A$, a local midpoint count either bounds the size of the current region, gives a density increase directly, or detects concentration in a local average of $A$.

The proof sorts the values of the local average by size and tracks their moments. Moderate values retain enough mass under smoothing to give a density increase. High values lead either to a stronger moment bound with a new averaging measure or to a candidate smoothing window. If smoothing fails to give a density increase, it lowers the maximum possible peak for the next search. Tracking both the moments and this cap bounds the number of attempts.

Write $L=2+\log(1/\alpha)$ for a region of density $\alpha$. For any sufficiently small fixed $\varepsilon>0$, a step that gains $h$ in logarithmic density adds at most $C_\varepsilon L^{2+\varepsilon}h$ frequency constraints. The gains $h$ sum to at most the logarithm of the reciprocal starting density, since density never exceeds one. Summing the costs and tracking the radii gives, for each fixed $\eta>0$,

$$
\log N\le C_\eta\bigl(2+\log(N/r_3(N))\bigr)^{4+\eta}.
$$

For $0<s<1/4$, choose $\eta$ so that $1/(4+\eta)>s$. Inverting the inequality gives the stated bound. The dependence on $\eta$ is why taking $s=1/4$ would require a further argument.

## Reproduce the verification

With [Elan](https://github.com/leanprover/elan) and Python 3 installed, run from the repository root.

```sh
lake exe cache get
python3 verify.py
```

Lean 4.34.1 checked the full statements for both $r_3(N)$ and individual subsets. The recorded run replayed 221 project modules with the kernel checker and audited 3,139 declarations. Both theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The verification record includes the pinned mathlib revision and a SHA-256 hash of the proof inputs.
