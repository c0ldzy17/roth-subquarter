import R3.Endpoint
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic

/-! # The posterior transition is a translation-invariant, symmetric positive kernel -/

open Finset Matrix
open scoped BigOperators Pointwise
namespace R3.ShiftLaw

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
open AdditivePath

/-- Diagonal translation of an entire observation bundle. -/
def markShift (m : ℕ) (g : G) : Equiv.Perm (G × (Fin m → G)) :=
  (Equiv.addRight g).prodCongr (Equiv.piCongrRight (fun _ => Equiv.addRight g))

omit [Fintype G] [DecidableEq G] in
theorem translated_bundle (S B : Finset G) (m : ℕ) (i g : G) (x : ↥S × (Fin m → ↥B)) :
    bundle S B m (i+g) x = markShift m g (bundle S B m i x) := by
  apply Prod.ext
  · change i+g+(x.1:G) = i+(x.1:G)+g
    abel
  · funext k
    change i+g+(x.2 k:G) = i+(x.2 k:G)+g
    abel

theorem translated_count (S B : Finset G) (m : ℕ) (i g : G) (z : G × (Fin m → G)) :
    Sampling.count (bundle S B m) (i+g) (markShift m g z) =
      Sampling.count (bundle S B m) i z := by
  unfold Sampling.count observationFiber
  simp only [translated_bundle, Equiv.apply_eq_iff_eq]

theorem translated_weight (S B : Finset G) (m : ℕ) (i j g : G) (z : G × (Fin m → G)) :
    Sampling.weight (bundle S B m) (i+g) (j+g) (markShift m g z) =
      Sampling.weight (bundle S B m) i j z := by
  unfold Sampling.weight
  rw [translated_count, translated_count]
  have he : (∑ y, Sampling.count (bundle S B m) y (markShift m g z)) =
      ∑ y, Sampling.count (bundle S B m) y z := by
    rw [← Equiv.sum_comp (Equiv.addRight g) (fun y => Sampling.count (bundle S B m) y (markShift m g z))]
    simp only [Equiv.coe_addRight, translated_count]
  rw [he]

theorem translated_kernel (S B : Finset G) (m : ℕ) (i j g : G) :
    kernel S B m (i+g) (j+g) = kernel S B m i j := by
  unfold kernel Reversible.step
  rw [← Equiv.sum_comp (markShift m g) (fun z => Sampling.weight (bundle S B m) (i+g) (j+g) z)]
  simp only [translated_weight]

/-- Position-independent law of the displacement. -/
noncomputable def law (S B : Finset G) (m : ℕ) (d : G) : ℝ := kernel S B m 0 d

theorem kernel_is_shift (S B : Finset G) (m : ℕ) (i j : G) :
    kernel S B m i j = law S B m (j-i) := by
  simpa [law, sub_add_cancel] using (translated_kernel S B m 0 (j-i) i)

theorem law_nonnegative (S B : Finset G) (m : ℕ) (d : G) : 0 ≤ law S B m d :=
  kernel_nonnegative S B m 0 d

theorem law_mass (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty) (m : ℕ) :
    ∑ d, law S B m d = 1 := kernel_rows S B hS hB m 0

theorem law_support (S B : Finset G) (m : ℕ) (d : G) (h : law S B m d ≠ 0) :
    d ∈ S-S := by simpa only [sub_zero] using kernel_support S B m 0 d h

theorem law_symmetric (S B : Finset G) (m : ℕ) (d : G) : law S B m (-d) = law S B m d := by
  have he : kernel S B m d 0 = kernel S B m 0 d := by
    unfold kernel Reversible.step
    apply sum_congr rfl
    intro z _
    unfold Sampling.weight
    rw [mul_comm (Sampling.count _ d z) (Sampling.count _ 0 z)]
  simpa [kernel_is_shift] using he

section Positive

variable {X H Z : Type*} [Fintype X] [Fintype H] [Fintype Z] [DecidableEq Z]

/-- A reversible posterior chain is positive semidefinite, independently of the
observation map or the transition's singularity. -/
theorem posterior_psd (obs : X → H → Z) (u : X → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * Reversible.step (Sampling.weight obs) i j * u j := by
  let n := Sampling.count obs
  let T := fun z => (Fintype.card H : ℝ) * ∑ y, n y z
  have hz (z : Z) : 0 ≤ T z := mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg (fun y _ => Nat.cast_nonneg (observationFiber (obs y) z)))
  have expand : (∑ i, ∑ j, u i * Reversible.step (Sampling.weight obs) i j * u j) =
      ∑ z, (∑ i, u i * n i z)^2 / T z := by
    simp only [Reversible.step, mul_sum, sum_mul]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro z _
    simp only [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    change u i * (n i z*n j z/T z) * u j = _
    ring
  rw [expand]
  exact sum_nonneg (fun z _ => div_nonneg (sq_nonneg _) (hz z))

end Positive
end R3.ShiftLaw
