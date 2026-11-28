import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Reversible two-sided exponential-moment estimates

A matrix entry dominated by the geometric mean of two nonnegative matrices
has the same domination by their powers. This lets one estimate a reversible
marked path with a *single* linear-in-length exponential-moment cost.
-/

open Finset Matrix
open scoped BigOperators

namespace R3.Reversible

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem pow_nonnegative (K : Matrix X X ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (k : ℕ) (i j : X) : 0 ≤ (K ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg (fun t _ => mul_nonneg (ih i t) (hK t j))

/-- Entrywise matrix Cauchy--Schwarz persists under iteration, without reversibility
or assumptions on the spectrum. -/
theorem power_domination (K F Q : Matrix X X ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hF : ∀ i j, 0 ≤ F i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (h : ∀ i j, K i j ≤ Real.sqrt (F i j) * Real.sqrt (Q i j)) (k : ℕ) (i j : X) :
    (K^k) i j ≤ Real.sqrt ((F^k) i j) * Real.sqrt ((Q^k) i j) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    calc
      _ ≤ ∑ t, (Real.sqrt ((F^k) i t) * Real.sqrt ((Q^k) i t)) *
          (Real.sqrt (F t j) * Real.sqrt (Q t j)) := by
        exact sum_le_sum (fun t _ => mul_le_mul (ih i t) (h t j) (hK t j) (by positivity))
      _ = ∑ t, Real.sqrt ((F^k) i t * F t j) * Real.sqrt ((Q^k) i t * Q t j) := by
        apply sum_congr rfl
        intro t _
        rw [Real.sqrt_mul (pow_nonnegative F hF k i t),
          Real.sqrt_mul (pow_nonnegative Q hQ k i t)]
        ring
      _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _
        (fun t => mul_nonneg (pow_nonnegative F hF k i t) (hF t j))
        (fun t => mul_nonneg (pow_nonnegative Q hQ k i t) (hQ t j))

/-- A rowwise one-step exponential bound accumulates multiplicatively. -/
theorem row_budget (F : Matrix X X ℝ) (hF : ∀ i j, 0 ≤ F i j)
    {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, ∑ j, F i j ≤ a) (k : ℕ) (i : X) :
    ∑ j, (F^k) i j ≤ a^k := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ' F, pow_succ' a]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ t, F i t * a^k := sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (ih t) (hF i t)
      _ = (∑ t, F i t) * a^k := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr i) (pow_nonneg ha k)

/-- A columnwise bound for the reverse exponential kernel. -/
theorem col_budget (Q : Matrix X X ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    {b : ℝ} (hb : 0 ≤ b) (hc : ∀ j, ∑ i, Q i j ≤ b) (k : ℕ) (j : X) :
    ∑ i, (Q^k) i j ≤ b^k := by
  have h := row_budget Q.transpose (fun i l => hQ l i) hb hc k j
  simpa only [← Matrix.transpose_pow, Matrix.transpose_apply] using h

/-- The endpoint difference of a state statistic telescopes along every path. -/
noncomputable def tilt (P : Matrix X X ℝ) (b : X → ℝ) (t : ℝ) : Matrix X X ℝ :=
  fun i j => Real.exp (t * (b j - b i)) * P i j

theorem tilt_power (P : Matrix X X ℝ) (b : X → ℝ) (t : ℝ) (k : ℕ) (i j : X) :
    ((tilt P b t)^k) i j = Real.exp (t * (b j - b i)) * (P^k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with hij
    · simp [hij]
    · simp
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    rw [ih]
    unfold tilt
    have he : Real.exp (t * (b l - b i)) * Real.exp (t * (b j - b l)) =
        Real.exp (t * (b j - b i)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← he]
    ring

/-- Total tilted mass from a set of starting states to a set of end states.
One bound is charged at the starts, the other at the ends. -/
theorem rectangle_budget (K F Q : Matrix X X ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hF : ∀ i j, 0 ≤ F i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (h : ∀ i j, K i j ≤ Real.sqrt (F i j) * Real.sqrt (Q i j))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : ∀ i, ∑ j, F i j ≤ a)
    (hc : ∀ j, ∑ i, Q i j ≤ b) (k : ℕ) (M U : Finset X) :
    (∑ ij ∈ M ×ˢ U, (K^k) ij.1 ij.2) ≤
      Real.sqrt ((M.card : ℝ) * a^k) * Real.sqrt ((U.card : ℝ) * b^k) := by
  have hfr : (∑ ij ∈ M ×ˢ U, (F^k) ij.1 ij.2) ≤ (M.card : ℝ) * a^k := by
    rw [Finset.sum_product]
    calc
      _ ≤ ∑ _i ∈ M, a^k := sum_le_sum (fun i _ =>
        (sum_le_univ_sum_of_nonneg (pow_nonnegative F hF k i)).trans
          (row_budget F hF ha hr k i))
      _ = _ := by simp
  have hqc : (∑ ij ∈ M ×ˢ U, (Q^k) ij.1 ij.2) ≤ (U.card : ℝ) * b^k := by
    rw [Finset.sum_product, sum_comm]
    calc
      _ ≤ ∑ _j ∈ U, b^k := sum_le_sum (fun j _ =>
        (sum_le_univ_sum_of_nonneg (fun i => pow_nonnegative Q hQ k i j)).trans
          (col_budget Q hQ hb hc k j))
      _ = _ := by simp
  calc
    _ ≤ ∑ ij ∈ M ×ˢ U, Real.sqrt ((F^k) ij.1 ij.2) * Real.sqrt ((Q^k) ij.1 ij.2) :=
      sum_le_sum (fun ij _ => power_domination K F Q hK hF hQ h k ij.1 ij.2)
    _ ≤ _ := (Real.sum_sqrt_mul_sqrt_le _
      (fun (ij : X × X) => pow_nonnegative F hF k ij.1 ij.2)
      (fun (ij : X × X) => pow_nonnegative Q hQ k ij.1 ij.2)).trans
      (mul_le_mul (Real.sqrt_le_sqrt hfr) (Real.sqrt_le_sqrt hqc)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

variable {Z : Type*} [Fintype Z]

/-- The kernel after summing over the common mark. -/
noncomputable def step (w : X → X → Z → ℝ) : Matrix X X ℝ := fun i j => ∑ z, w i j z

/-- Marked step with exponential weight on the observed error from its start. -/
noncomputable def errorStep (w : X → X → Z → ℝ) (b : X → ℝ) (u : Z → ℝ) (t : ℝ) :
    Matrix X X ℝ := fun i j => ∑ z, w i j z * Real.exp (t * (u z - b i))

omit [Fintype X] [DecidableEq X] in
theorem marked_step_domination (w : X → X → Z → ℝ)
    (hw : ∀ i j z, 0 ≤ w i j z) (hsym : ∀ i j z, w i j z = w j i z)
    (b : X → ℝ) (u : Z → ℝ) (t : ℝ) (i j : X) :
    tilt (step w) b t i j ≤ Real.sqrt (errorStep w b u (2*t) i j) *
      Real.sqrt (errorStep w b u (-2*t) j i) := by
  simp only [tilt, step, errorStep, Finset.mul_sum]
  calc
    _ = ∑ z, Real.sqrt (w i j z * Real.exp (2*t*(u z-b i))) *
        Real.sqrt (w j i z * Real.exp (-2*t*(u z-b j))) := by
      apply sum_congr rfl
      intro z _
      rw [← hsym i j z, Real.sqrt_mul (hw i j z), Real.sqrt_mul (hw i j z),
        ← Real.exp_half, ← Real.exp_half]
      have he : Real.exp (2*t*(u z-b i)/2) * Real.exp (-2*t*(u z-b j)/2) =
          Real.exp (t * (b j-b i)) := by rw [← Real.exp_add]; congr 1; ring
      rw [← he]
      calc
        _ = (Real.sqrt (w i j z) * Real.sqrt (w i j z)) *
            (Real.exp (2*t*(u z-b i)/2) * Real.exp (-2*t*(u z-b j)/2)) := by
              rw [Real.mul_self_sqrt (hw i j z)]
              ring
        _ = _ := by ring
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _
      (fun z => mul_nonneg (hw i j z) (Real.exp_pos _).le)
      (fun z => mul_nonneg (hw j i z) (Real.exp_pos _).le)

/-- Two-sided MGF for an arbitrary number of steps. The mark may depend on the
whole edge and both directions see the very same observation. -/
theorem endpoint_exponential_bound (w : X → X → Z → ℝ)
    (hw : ∀ i j z, 0 ≤ w i j z) (hsym : ∀ i j z, w i j z = w j i z)
    (b : X → ℝ) (u : Z → ℝ) (t : ℝ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : ∀ i, ∑ j, errorStep w b u (2*t) i j ≤ a)
    (hr : ∀ j, ∑ i, errorStep w b u (-2*t) j i ≤ c) (k : ℕ) (M U : Finset X) :
    (∑ ij ∈ M ×ˢ U, Real.exp (t * (b ij.2 - b ij.1)) * ((step w)^k) ij.1 ij.2) ≤
      Real.sqrt ((M.card : ℝ) * a^k) * Real.sqrt ((U.card : ℝ) * c^k) := by
  have he (s : ℝ) (i j : X) : 0 ≤ errorStep w b u s i j :=
    sum_nonneg fun z _ => mul_nonneg (hw i j z) (Real.exp_pos _).le
  simpa only [tilt_power] using rectangle_budget (tilt (step w) b t)
    (errorStep w b u (2*t)) (errorStep w b u (-2*t)).transpose
    (fun i j => mul_nonneg (Real.exp_pos _).le (sum_nonneg (fun z _ => hw i j z)))
    (he _) (fun i j => he _ j i) (marked_step_domination w hw hsym b u t) ha hc hf hr k M U

end R3.Reversible
