import R3.RichRestart
import R3.BohrSmoothing

/-! Uniformize the two rich-sift inputs. The inner lens is exactly a uniform
intersection. On the other side, a bounded probability with a quarter hit has
a live uniform subset giving a three-sixteenths hit and a controlled support
ratio after arbitrary enlargement. -/
open Finset
open scoped BigOperators Pointwise
namespace R3.UniformRichLens
open RichExtraction
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def intersection (T : Finset G) {k : ℕ} (v : Fin k → G) : Finset G :=
  T.filter (fun x => ∀ i, x+v i ∈ T)

theorem left_indicator (T : Finset G) {k : ℕ} (v : Fin k → G) :
    leftLens (mask T) v = mask (intersection T v) := by
  classical
  funext z
  by_cases hz : z ∈ T
  · by_cases ha : ∀ i, z+v i ∈ T
    · simp [leftLens,intersection,mask,hz,ha]
    · obtain ⟨i,hi⟩ := not_forall.mp ha
      have zero : (∏ j, mask T (z+v j)) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [mask,hi])
      rw [leftLens,zero,mul_zero]
      simp [intersection,mask,hz,ha]
  · simp [leftLens,intersection,mask,hz]

theorem uniform_eq (T : Finset G) : RichExtraction.normalize (mask T) = Bohr.uniform T := by
  classical
  funext x
  by_cases hx : x ∈ T <;> simp [RichExtraction.normalize, mass_mask, mask, Bohr.uniform, hx, one_div]

theorem left_uniform (T : Finset G) {k : ℕ} (v : Fin k → G) :
    RichExtraction.normalize (leftLens (mask T) v) = Bohr.uniform (intersection T v) := by
  rw [left_indicator,uniform_eq]

noncomputable def supp (a : G → ℝ) : Finset G := univ.filter (fun x => 0 < a x)

noncomputable def response (F : Finset G) (a : G → ℝ) (y : G) : ℝ :=
  ∑ x, a x*mask F (x+y)

theorem hit_response (F : Finset G) (a b : G → ℝ) :
    hit F (conv a b) = ∑ y, b y*response F a y := by
  classical
  have mark : hit F (conv a b) = ∑ z, conv a b z*mask F z := by
    unfold hit
    simp [mask,mul_ite]
  rw [mark,sum_conv_mul,Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  unfold response
  rw [Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

omit [DecidableEq G] in
theorem response_bounds (F : Finset G) (a : G → ℝ) (ha : ∀ x, 0 ≤ a x)
    (ma : mass a = 1) (y : G) : 0 ≤ response F a y ∧ response F a y ≤ 1 := by
  constructor
  · exact sum_nonneg (fun x _ => mul_nonneg (ha _) (mask_nonneg F _))
  · rw [← ma]
    exact sum_le_sum (fun x _ => mul_le_of_le_one_right (ha x) (mask_le_one F (x+y)))

omit [AddCommGroup G] [DecidableEq G] in
theorem mass_uniform (Y : Finset G) (hY : Y.Nonempty) : mass (Bohr.uniform Y) = 1 :=
  Bohr.uniform_mass Y hY

omit [AddCommGroup G] [Fintype G] in
theorem uniform_nonnegative (Y : Finset G) (x : G) : 0 ≤ Bohr.uniform Y x := by
  classical
  by_cases hx : x ∈ Y <;> simp [Bohr.uniform,hx]

/-- The selection is by response, preserving the source point masses and the
test. On the retained subset every individual receiver atom already has the
promised response. -/
theorem select_receiver (F : Finset G) (a b : G → ℝ) {U : ℝ}
    (ha : ∀ z, 0 ≤ a z) (ma : mass a=1)
    (hb : ∀ z, 0 ≤ b z) (mb : mass b=1) (cap : ∀ z, b z ≤ U)
    (hit0 : 1/4 ≤ hit F (conv a b)) :
    ∃ Y : Finset G, Y.Nonempty ∧ Y ⊆ supp b ∧ 1/16 ≤ U*(Y.card:ℝ) ∧
      (∀ y ∈ Y, 3/16 ≤ response F a y) ∧
      3/16 ≤ hit F (conv a (Bohr.uniform Y)) := by
  classical
  let Y := (supp b).filter (fun y => 3/16 ≤ response F a y)
  have sub : Y ⊆ supp b := filter_subset _ _
  have good (y : G) (hy : y ∈ Y) : 3/16 ≤ response F a y := (mem_filter.mp hy).2
  have domination (y : G) : b y*response F a y ≤ b y*(3/16) + U*mask Y y := by
    by_cases hy : y ∈ Y
    · rw [show mask Y y=1 by simp [mask,hy],mul_one]
      exact (mul_le_of_le_one_right (hb _) (response_bounds F a ha ma y).2).trans
        ((cap y).trans (by linarith [hb y]))
    · rw [show mask Y y=0 by simp [mask,hy], mul_zero, add_zero]
      by_cases hpos : 0 < b y
      · have lo : response F a y < 3/16 := by
          by_contra! H
          exact hy (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ y,hpos⟩,H⟩)
        exact mul_le_mul_of_nonneg_left lo.le (hb y)
      · simp [le_antisymm (le_of_not_gt hpos) (hb y)]
  have hsum := sum_le_sum (s := (univ : Finset G)) (fun y _ => domination y)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  change _ ≤ mass b*(3/16) + U*mass (mask Y) at hsum
  rw [mb,mass_mask,one_mul] at hsum
  rw [hit_response] at hit0
  have size : (1:ℝ)/16 ≤ U*(Y.card:ℝ) := by linarith
  have live : Y.Nonempty := by
    by_contra! h
    simp [h] at size
    linarith
  refine ⟨Y,live,sub,size,good,?_⟩
  rw [hit_response]
  have point (y : G) : Bohr.uniform Y y * (3/16) ≤ Bohr.uniform Y y * response F a y := by
    by_cases hy : y∈Y
    · exact mul_le_mul_of_nonneg_left (good y hy) (uniform_nonnegative _ _)
    · simp [Bohr.uniform,hy]
  have hs := sum_le_sum (s := (univ : Finset G)) (fun y _ => point y)
  rw [← Finset.sum_mul,Bohr.uniform_mass Y live,one_mul] at hs
  exact hs

/-- Enlargement cost of a substituted uniform receiver. -/
theorem cost_after_enlargement (D Y : Finset G) (b : G → ℝ) {U : ℝ}
    (live : Y.Nonempty) (sub : Y ⊆ supp b) (size : 1/16 ≤ U*(Y.card:ℝ)) :
    ((Y+D).card:ℝ)/Y.card ≤ 16*((supp b+D).card:ℝ)*U := by
  have yp : 0 < (Y.card:ℝ) := by exact_mod_cast live.card_pos
  have inclusion : Y+D ⊆ supp b+D := Finset.add_subset_add sub (Subset.rfl)
  have cmp : ((Y+D).card:ℝ) ≤ (supp b+D).card := by exact_mod_cast card_le_card inclusion
  have pp := mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (supp b+D).card : (0:ℝ) ≤ _)
  apply (div_le_iff₀ yp).mpr
  nlinarith only [cmp,pp]

end R3.UniformRichLens
