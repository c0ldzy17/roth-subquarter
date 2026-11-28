import R3.Averaging
import R3.Reversible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Uniform observations and their reversible posterior chain -/

open Finset Matrix
open scoped BigOperators
namespace R3.Sampling

variable {X H Z : Type*} [Fintype X] [Fintype H] [Fintype Z]
    [DecidableEq X] [DecidableEq Z] [Nonempty H]

/-- Number of samples from a state with a given observation. -/
noncomputable def count (obs : X → H → Z) (i : X) (z : Z) : ℝ := observationFiber (obs i) z

omit [Fintype X] [DecidableEq X] [Nonempty H] in
theorem observed_sum (obs : X → H → Z) (v : Z → ℝ) (i : X) :
    ∑ z, count obs i z * v z = ∑ h, v (obs i h) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := obs i)
      (fun _ _ => mem_univ _) (fun h => v (obs i h))]
  apply sum_congr rfl
  intro z _
  rw [count, observationFiber, ← nsmul_eq_mul, ← Finset.sum_const]
  apply sum_congr rfl
  intro h hh
  rw [(mem_filter.mp hh).2]

/-- Joint edge and common mark after posterior resampling. -/
noncomputable def weight (obs : X → H → Z) (i j : X) (z : Z) : ℝ :=
  (count obs i z * count obs j z) / ((Fintype.card H : ℝ) * ∑ y, count obs y z)

omit [Fintype X] [Fintype Z] [DecidableEq X] [Nonempty H] in
theorem count_nonneg (obs : X → H → Z) (i : X) (z : Z) : 0 ≤ count obs i z :=
  Nat.cast_nonneg _

omit [Fintype Z] [DecidableEq X] [Nonempty H] in
theorem weight_nonneg (obs : X → H → Z) (i j : X) (z : Z) : 0 ≤ weight obs i j z :=
  div_nonneg (mul_nonneg (count_nonneg ..) (count_nonneg ..))
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun y _ => count_nonneg obs y z))

omit [Fintype Z] [DecidableEq X] [Nonempty H] in
theorem weight_symm (obs : X → H → Z) (i j : X) (z : Z) :
    weight obs i j z = weight obs j i z := by
  simp only [weight, mul_comm (count obs i z) (count obs j z)]

omit [Fintype Z] [DecidableEq X] in
/-- Forward marginal recovers the original observed law exactly. -/
theorem weight_sum (obs : X → H → Z) (i : X) (z : Z) :
    ∑ j, weight obs i j z = count obs i z / Fintype.card H := by
  have hn : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht : count obs i z ≤ ∑ y, count obs y z :=
    Finset.single_le_sum (fun y _ => count_nonneg obs y z) (Finset.mem_univ i)
  simp only [weight, ← Finset.sum_div, ← Finset.mul_sum]
  by_cases he : ∑ y, count obs y z = 0
  · have hi : count obs i z = 0 := by linarith [count_nonneg obs i z]
    simp [hi]
  · field_simp

omit [DecidableEq X] in
theorem forward_mgf (obs : X → H → Z) (b : X → ℝ) (u : Z → ℝ) (t : ℝ) (i : X) :
    ∑ j, Reversible.errorStep (weight obs) b u t i j =
      (∑ h, Real.exp (t * (u (obs i h) - b i))) / Fintype.card H := by
  simp only [Reversible.errorStep]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul, weight_sum]
  rw [← observed_sum obs (fun z => Real.exp (t * (u z - b i))) i, Finset.sum_div]
  apply sum_congr rfl
  intro z _
  ring

/-- The complete k-step MGF for actual resampling of an arbitrary finite
observation, with its one-step estimate made explicit. -/
theorem posterior_path_mgf (obs : X → H → Z) (b : X → ℝ) (u : Z → ℝ) (t : ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : ∀ i, (∑ h, Real.exp (2*t*(u (obs i h)-b i))) / Fintype.card H ≤ a)
    (hr : ∀ i, (∑ h, Real.exp (-2*t*(u (obs i h)-b i))) / Fintype.card H ≤ c)
    (k : ℕ) (M U : Finset X) :
    (∑ ij ∈ M ×ˢ U, Real.exp (t*(b ij.2-b ij.1)) *
      ((Reversible.step (weight obs))^k) ij.1 ij.2) ≤
      Real.sqrt ((M.card : ℝ)*a^k) * Real.sqrt ((U.card : ℝ)*c^k) := by
  refine Reversible.endpoint_exponential_bound (weight obs) (weight_nonneg obs) (weight_symm obs) b u
    t ha hc ?_ ?_ k M U
  · intro i
    rw [forward_mgf]
    exact hf i
  · intro i
    rw [forward_mgf]
    exact hr i

end R3.Sampling
