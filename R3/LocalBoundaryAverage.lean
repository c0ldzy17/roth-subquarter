import R3.LocalizedMidpoint

/-! A single averaged reflected-boundary estimate suffices for the local
midpoint discrepancy. No subset of good points is an input. -/

open scoped BigOperators
open Finset R3.Unbalancing R3.RichExtraction R3.MidpointSeed R3.LocalizedMidpoint
namespace R3.LocalBoundaryAverage

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private theorem mixed_le_card (A B : Finset G) (z : G) : conv (ind A) (ind B) z ≤ A.card := by
  rw [← mass_ind A]
  unfold conv
  apply sum_le_sum
  intro x _
  by_cases hx : x ∈ A <;> by_cases hy : z-x ∈ B <;> simp [ind,hx,hy]

/-- boundary is the weighted mean number of source points missing their
reflections in B. At most half the midpoint mass can have coverage below 7/8. -/
theorem averaged_seed {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ThreeAPFree (A : Set G)) (large : 4*(B.card:ℝ) ≤ (A.card:ℝ)^2)
    (h : G → ℝ) (hh : ∀ x, 0 ≤ h x)
    (boundary : (∑ a ∈ A, conv h h (a+a) * ((A.card:ℝ)-conv (ind A) (ind B) (a+a))) ≤
      ((A.card:ℝ)/16) * ∑ a ∈ A, conv h h (a+a)) (m : ℕ) :
    ((∑ a ∈ A, conv h h (a+a))/2) * (1/2:ℝ)^(2*m) ≤
      ∑ z, autocorr h z * (autocorr (localBalanced A B) z)^(2*m) := by
  classical
  let s : ℝ := A.card
  let M (a : G) := conv (ind A) (ind B) (a+a)
  let w (a : G) := conv h h (a+a)
  let good (a : G) := (7/8:ℝ)*s ≤ M a
  let T := A.filter good
  have hT : T ⊆ A := filter_subset ..
  have hs : 0 < s := by dsimp [s]; exact_mod_cast hA.card_pos
  have mw (a : G) : 0 ≤ w a := sum_nonneg (fun x _ => mul_nonneg (hh x) (hh _))
  have miss (a : G) : 0 ≤ s-M a := sub_nonneg.mpr (mixed_le_card ..)
  have mark (a : G) :
      (s/8)*w a ≤ (if good a then (s/8)*w a else 0) + w a*(s-M a) := by
    by_cases hg : good a
    · simp [hg]
      linarith [mul_nonneg (mw a) (miss a)]
    · simp [hg]
      have e : M a < 7/8*s := lt_of_not_ge hg
      have low : s/8 ≤ s-M a := by linarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_left low (mw a)
  have bound := sum_le_sum (s := A) (fun i _ => mark i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum] at bound
  change s/8*(∑ a ∈ A,w a) ≤ s/8*(∑ a ∈ T,w a) + ∑ a ∈ A,w a*(s-M a) at bound
  change (∑ a ∈ A, w a*(s-M a)) ≤ s/16*∑ a ∈ A, w a at boundary
  have mass : (∑ a ∈ A,w a)/2 ≤ ∑ a ∈ T,w a := by
    apply (mul_le_mul_iff_of_pos_left hs).mp
    linarith only [bound,boundary]
  have push : (∑ z ∈ doubles T, conv h h z) = ∑ a ∈ T,w a := by
    unfold doubles
    apply Finset.sum_image
    intro a ha b hb eq
    exact hf (hT ha) (hT hb) (hT ha) eq
  have old := robust_seed hA hB hf large hT
    (fun a ha => (Finset.mem_filter.mp ha).2) h hh m
  rw [push] at old
  exact (mul_le_mul_of_nonneg_right mass (by positivity)).trans old

end R3.LocalBoundaryAverage
