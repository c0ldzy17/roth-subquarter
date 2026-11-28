import R3.ModeratePowerBudget
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Actual number of moderate trials, retained hit precision, and physical
receiver price on the normalized input scale. -/
namespace R3.ModeratePhysicalPrice
open ModerateTrialSelection

theorem horizon_log {X : ℝ} (hx : 1 ≤ X) : (length X:ℝ) ≤ 8*(1+Real.log X) := by
  have xp : 0<X := by linarith
  have lo : 0 ≤ Real.log X := Real.log_nonneg hx
  have half : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lp : 0<Real.log 2 := by linarith
  have six : Real.log 6 ≤ 3*Real.log 2 := by
    have u := Real.log_le_log (by norm_num : 0<(6:ℝ)) (by norm_num : (6:ℝ)≤2^3)
    simpa only [Real.log_pow,Nat.cast_ofNat] using u
  have cmp := Real.log_le_log (by positivity : 0<2*(2+X)) (show 2*(2+X) ≤ 6*X by linarith)
  rw [Real.log_mul (by norm_num) xp.ne'] at cmp
  have j := (length_spec (L:=X) (by linarith)).2.2
  have a : Real.log (2*(2+X))/Real.log 2 ≤ 3+2*Real.log X := by
    rw [div_le_iff₀ lp]
    nlinarith only [cmp,six,mul_le_mul_of_nonneg_left half lo]
  linarith

/-- If the original hit has mass c X^(-u) or more, the exact choice
e = κ/(2048J) contributes one logarithm times X^u to the reciprocal price. -/
theorem moderate_error {X κ e c u : ℝ} (hx : 1≤X) (hc : 0<c)
    (hit : c*X^(-u) ≤ κ) (precision : e = κ/(2048*(length X:ℝ))) :
    0 < e ∧ 1/e ≤ (16384/c)*(1+Real.log X)*X^u := by
  have xp : 0<X := by linarith
  have jp : 0<(length X:ℝ) := by exact_mod_cast (length_spec (L:=X) (by linarith)).1
  have kp : 0<κ := (mul_pos hc (Real.rpow_pos_of_pos xp (-u))).trans_le hit
  have J := horizon_log hx
  have cru : c ≤ κ*X^u := by
    have l := mul_le_mul_of_nonneg_right hit (Real.rpow_nonneg xp.le u)
    rwa [mul_assoc, ←Real.rpow_add xp, neg_add_cancel, Real.rpow_zero, mul_one] at l
  have inv : 1/κ ≤ X^u/c := by
    apply (div_le_div_iff₀ kp hc).mpr
    simpa [mul_comm] using cru
  rw [precision]
  refine ⟨by positivity,?_⟩
  calc
    1/(κ/(2048*(length X:ℝ))) = 2048*(length X:ℝ)*(1/κ) := by field_simp
    _ ≤ 2048*(8*(1+Real.log X))*(X^u/c) :=
      mul_le_mul (mul_le_mul_of_nonneg_left J (by norm_num)) inv (by positivity)
        (by have := Real.log_nonneg hx; positivity)
    _ = _ := by ring

theorem quadratic_receiver {X : ℝ} (hx : 1≤X) :
    1+128*X^2 ≤ 129*X^(2:ℝ) := by
  norm_cast
  have z := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hx 2
  linarith

end R3.ModeratePhysicalPrice
