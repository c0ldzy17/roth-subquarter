import R3.Unbalancing
import R3.RichExtraction

/-! The physical-space sum-to-difference inequality used at the start of the
local arithmetic argument. All sums use counting measure. The exact defect
keeps the loss from reversing the displacement tuple visible. -/

open scoped BigOperators
open Finset R3.Unbalancing R3.RichExtraction

namespace R3.LocalMomentTransfer

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Count or weight the common translates of a displacement tuple. -/
noncomputable def pattern {p : ℕ} (h f : G → ℝ) (v : Fin p → G) : ℝ :=
  ∑ x, h x * ∏ i, f (x + v i)

private theorem sum_conv_test (h k F : G → ℝ) :
    (∑ z, conv h k z * F z) = ∑ x, ∑ y, (h x * k y) * F (x+y) := by
  unfold conv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  have e := Equiv.sum_comp (Equiv.addLeft x) (fun z => h x * k (z-x) * F z)
  simpa [Equiv.coe_addLeft] using e.symm

private theorem conv_as_pair (f g : G → ℝ) (x y : G) :
    conv f g (x+y) = ∑ s, f (x+s) * g (y-s) := by
  unfold conv
  have e := Equiv.sum_comp (Equiv.addLeft x) (fun z => f z * g ((x+y)-z))
  simpa only [Equiv.coe_addLeft, show ∀ s, x+y-(x+s)=y-s by intro s; abel] using e.symm

private theorem sum_corr_test (h F : G → ℝ) :
    (∑ d, autocorr h d * F d) = ∑ x, ∑ y, h x * h y * F (x-y) := by
  unfold autocorr
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  have e := Equiv.sum_comp (Equiv.subLeft x) (fun y => h x * h y * F (x-y))
  simpa using e

/-- Disjoint endpoints factor after the displacement tuple is fixed. -/
theorem convolution_moment (h k f g : G → ℝ) (p : ℕ) :
    (∑ z, conv h k z * (conv f g z)^p) =
      ∑ v : Fin p → G, pattern h f v * pattern k g (-v) := by
  rw [sum_conv_test]
  simp_rw [conv_as_pair]
  rw [← R3.Sifting.tuple_tilt p (fun x s => f (x+s)) (fun y s => g (y-s))
    (fun x y => h x*k y)]
  apply sum_congr rfl
  intro v _
  unfold pattern
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Pi.neg_apply, ← sub_eq_add_neg]
  ring

/-- The localized correlation moment is a sum of squares of actual pattern sums. -/
theorem correlation_moment (h f : G → ℝ) (p : ℕ) :
    (∑ z, autocorr h z * (autocorr f z)^p) =
      ∑ v : Fin p → G, (pattern h f v)^2 := by
  rw [sum_corr_test]
  simp_rw [corr_as_gram]
  rw [← R3.Sifting.tuple_tilt p (fun x s => f (x+s)) (fun y s => f (y+s))
    (fun x y => h x*h y)]
  apply sum_congr rfl
  intro v _
  unfold pattern
  rw [sq, Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  ring

/-- Weighted sum-to-difference comparison for two arbitrary real signals and
two independent, possibly asymmetric, local windows. -/
theorem mixed_moment_sq (h k f g : G → ℝ) (p : ℕ) :
    (∑ z, conv h k z * (conv f g z)^p)^2 ≤
      (∑ z, autocorr h z * (autocorr f z)^p) *
      (∑ z, autocorr k z * (autocorr g z)^p) := by
  rw [convolution_moment, correlation_moment, correlation_moment]
  have e := Equiv.sum_comp (Equiv.neg (Fin p → G)) (fun v => (pattern k g v)^2)
  calc
    _ ≤ (∑ v : Fin p → G, (pattern h f v)^2) * ∑ v : Fin p → G, (pattern k g (-v))^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [show (∑ v : Fin p → G, (pattern k g (-v))^2) =
        ∑ v : Fin p → G, (pattern k g v)^2 from e]

/-- Exact remainder in the self-convolution comparison. This formula also
holds at odd orders and for signed signals or signed local windows. -/
theorem self_moment_defect (h f : G → ℝ) (p : ℕ) :
    2 * ((∑ z, autocorr h z * (autocorr f z)^p) -
      ∑ z, conv h h z * (conv f f z)^p) =
      ∑ v : Fin p → G, (pattern h f v - pattern h f (-v))^2 := by
  rw [correlation_moment, convolution_moment]
  have e : (∑ v : Fin p → G, (pattern h f (-v))^2) =
      ∑ v : Fin p → G, (pattern h f v)^2 :=
    Equiv.sum_comp (Equiv.neg (Fin p → G)) (fun v => (pattern h f v)^2)
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc (2:ℝ), ← Finset.mul_sum]
  linarith

theorem self_moment_le (h f : G → ℝ) (p : ℕ) :
    (∑ z, conv h h z * (conv f f z)^p) ≤ ∑ z, autocorr h z * (autocorr f z)^p := by
  have z := self_moment_defect h f p
  have nonneg : 0 ≤ ∑ v : Fin p → G, (pattern h f v-pattern h f (-v))^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

end R3.LocalMomentTransfer
