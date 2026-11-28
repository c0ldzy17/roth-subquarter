import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Finite tuple expansion and simultaneous selection used in the mixed-moment sift. -/

open scoped BigOperators
namespace R3.Sifting

/-- Summing independent tuple weights produces the power tilt of the pair law.
A factor depending on the two endpoints may be kept throughout. -/
theorem tuple_tilt {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (p : ℕ) (a : X → S → ℝ) (b : Y → S → ℝ) (v : X → Y → ℝ) :
    (∑ t : Fin p → S, ∑ x, ∑ y,
      v x y * (∏ i, a x (t i)) * (∏ i, b y (t i))) =
    ∑ x, ∑ y, v x y * (∑ s, a x s * b y s) ^ p := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin p) (s : S) => a x s * b y s)]
  simp

/-- A finite weighted Cauchy--Schwarz bound on an arbitrarily chosen event. -/
theorem weighted_square {I : Type*} (S : Finset I) (w f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i)^2 ≤
      (∑ i ∈ S, w i) * ∑ i ∈ S, w i * (f i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * f i)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] using h

/-- A high-slope tuple can meet both entropy caps at once. The slope and the
two costs are normalized to have respectively mean one and mean at most one. -/
theorem simultaneous_selection {I : Type*} [Fintype I] (w f u v : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (mass : ∑ i, w i = 1) (mean : ∑ i, w i * f i = 1)
    (uMean : ∑ i, w i * u i ≤ 1) (vMean : ∑ i, w i * v i ≤ 1)
    {V ε : ℝ} (hV : 0 < V) (hε : 0 < ε) (hε' : ε ≤ 1)
    (second : ∑ i, w i * (f i)^2 ≤ V) :
    ∃ i, 1 - ε ≤ f i ∧ u i ≤ 4*V/ε^2 ∧ v i ≤ 4*V/ε^2 := by
  classical
  let M := 4 * V / ε ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  let bad : I → Prop := fun i => M < u i ∨ M < v i
  let B := Finset.univ.filter bad
  let G := Finset.univ.filter (fun i => ¬bad i)
  have hcost : ∑ i, w i * (u i + v i) ≤ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  have hbad : (∑ i ∈ B, w i) * M ≤ 2 := calc
    _ = ∑ i ∈ B, w i * M := Finset.sum_mul ..
    _ ≤ ∑ i ∈ B, w i * (u i + v i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hb : bad i := (Finset.mem_filter.mp hi).2
      rcases hb with h | h <;> apply mul_le_mul_of_nonneg_left _ (hw i) <;>
        linarith [hu i, hv i]
    _ ≤ ∑ i, w i * (u i + v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun i _ _ => mul_nonneg (hw i) (add_nonneg (hu i) (hv i)))
    _ ≤ 2 := hcost
  have hmass : ∑ i ∈ B, w i ≤ ε ^ 2 / (2 * V) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*V)).2
    dsimp [M] at hbad
    field_simp [ne_of_gt hε] at hbad
    linarith
  have hsecondB : ∑ i ∈ B, w i * (f i)^2 ≤ V :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
       (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))).trans second
  have hsq := (weighted_square B w f hw).trans
    (mul_le_mul hmass hsecondB
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))) (by positivity))
  have ht : ε ^ 2 / (2*V) * V = ε^2 / 2 := by field_simp
  rw [ht] at hsq
  have hsmall : ∑ i ∈ B, w i * f i < ε := by
    by_contra! ha
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ (∑ i ∈ B, w i * f i) + ε),
      sq_pos_of_pos hε]
  by_contra! h
  have hGmass : ∑ i ∈ G, w i ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset ..) (fun i _ _ => hw i)).trans mass.le
  have hG : ∑ i ∈ G, w i * f i ≤ 1 - ε := calc
    _ ≤ ∑ i ∈ G, w i * (1-ε) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : ¬bad i := (Finset.mem_filter.mp hi).2
      have hui : u i ≤ M := le_of_not_gt (fun hc => hi' (Or.inl hc))
      have hvi : v i ≤ M := le_of_not_gt (fun hc => hi' (Or.inr hc))
      apply mul_le_mul_of_nonneg_left _ (hw i)
      by_contra! hfi
      exact (not_lt_of_ge hvi) ((h i hfi.le hui))
    _ = (∑ i ∈ G, w i) * (1-ε) := (Finset.sum_mul ..).symm
    _ ≤ 1 * (1-ε) := mul_le_mul_of_nonneg_right hGmass (sub_nonneg.mpr hε')
    _ = _ := one_mul _
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ bad (fun i => w i * f i)
  change (∑ i ∈ B, w i * f i) + (∑ i ∈ G, w i * f i) = _ at hsplit
  linarith

end R3.Sifting
