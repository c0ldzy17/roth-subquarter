import R3.AdaptiveWindowTransfer
import R3.AdaptiveTrialSelection

/-! Common rank coefficient for the actual finite posterior construction. -/
namespace R3.ModeratePhysicalPrice

/-- Upper coefficient for every trial with the same cutoff, receiver budget
and error. The additive rounding and the Riesz constant are included. -/
noncomputable def unitFee (b : ℕ) (P e : ℝ) : ℝ :=
  16*((b:ℝ)+1)*(2+9*P/e^2) + (16*Real.log 4+1)

theorem unitFee_nonneg (b : ℕ) {P e : ℝ} (hP : 0≤P) : 0≤unitFee b P e := by
  unfold unitFee
  positivity

/-- The formula from the physical sampler has a fee linear in the preceding
trial's cap, including all ceilings and its fixed log-four term. -/
theorem fee_le_cap (b : ℕ) {P Q e c : ℝ} (hP : 0≤P) (hQ : 0≤Q)
    (he : 0<e) (hc : 1≤c) (hq : Q≤c) :
    (AdaptiveWindowTransfer.fee b P Q e : ℝ) ≤ unitFee b P e*c := by
  have coeff : 0 ≤ 16*((b:ℝ)+1)*(2+9*P/e^2) := by positivity
  have base : 0 ≤ 16*Real.log 4+1 := by positivity
  have t := mul_le_mul_of_nonneg_left hq coeff
  have u := mul_le_mul_of_nonneg_left hc base
  unfold unitFee
  linarith only [t,u, AdaptiveWindowTransfer.fee_le b hP hQ he]

end R3.ModeratePhysicalPrice
