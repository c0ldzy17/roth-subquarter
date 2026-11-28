import R3.ModerateDyadicScale

/-! End-to-end scalar price for a normalized moderate hit in the real
physical trial, with all horizon, precision and ceiling choices fixed. -/
namespace R3.ModeratePhysicalPrice
open ModerateTrial ModerateTrialSelection

theorem seed_scale (v : ℝ) (hv : 0<v) :
    ∃ C : ℝ, 1≤C ∧ ∀ {n : ℕ} [NeZero n] (A H : Finset (ZMod n)) {X κ e : ℝ},
    2≤X → (1/128:ℝ)*X^(-v)≤κ → e=κ/(2048*(length X:ℝ)) →
    (H.card:ℝ)/A.card≤2*Real.exp X →
    unitFee (time A H e) (1+128*X^2) e ≤ C*X^(2+5*v) ∧
    (time A H e:ℝ)+1 ≤ C*(1+Real.log X) ∧
    1/e ≤ C*X^(v+1) ∧ ((2^time A H e:ℕ):ℝ) ≤ C*X := by
  let E : ℝ := 16384/(1/128:ℝ)
  let B : ℝ := 14*(1+Real.log (4+E+v))
  let F : ℝ := 16*(B*(1+1/v))*(2+9*129*(E*(1+1/v))^2)+(16*Real.log 4+1)
  let T : ℝ := 32*(3+E+v)
  let C := max 1 (max F (max B (max E T)))
  have ef : E≤C := (le_max_left E T).trans ((le_max_right B _).trans
    ((le_max_right F _).trans (le_max_right 1 _)))
  have tf : T≤C := (le_max_right E T).trans ((le_max_right B _).trans
    ((le_max_right F _).trans (le_max_right 1 _)))
  have bf : B≤C := (le_max_left B _).trans
    ((le_max_right F _).trans (le_max_right 1 _))
  have ff : F≤C := (le_max_left F _).trans (le_max_right 1 _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro n _ A H X κ e hX hit precision size
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have e0 : 0≤E := by dsimp [E]; norm_num
  have bc : 0≤B := by dsimp [B]; have := Real.log_nonneg (show 1≤4+E+v by linarith); positivity
  obtain ⟨he,err⟩ := moderate_error x1 (by norm_num : (0:ℝ)<1/128) hit precision
  change 1/e ≤ E*(1+Real.log X)*X^v at err
  obtain ⟨power,clock⟩ := time_scale A H hX hv.le e0 he size err
  change (time A H e:ℝ)+1 ≤ B*(1+Real.log X) at clock
  have recv : 1+128*X^2 ≤ 129*X^(2+(0:ℝ)) := by simpa using quadratic_receiver x1
  have fee := unitFee_moderate (time A H e) x1 (by positivity) he (by norm_num : (0:ℝ)≤129)
    bc e0 (le_refl 0) hv.le hv recv clock err
  have fee' : unitFee (time A H e) (1+128*X^2) e ≤ F*X^(2+5*v) := by
    simpa only [add_zero,show 2+2*v+3*v=2+5*v by ring] using fee
  have lg : 1+Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos xp]
  have lp : 0≤1+Real.log X := by linarith [Real.log_nonneg x1]
  refine ⟨fee'.trans (mul_le_mul_of_nonneg_right ff (by positivity)),
    clock.trans (mul_le_mul_of_nonneg_right bf lp),?_,
    power.trans (mul_le_mul_of_nonneg_right tf xp.le)⟩
  calc
    1/e ≤ E*(1+Real.log X)*X^v := err
    _ ≤ C*X*X^v := mul_le_mul_of_nonneg_right (mul_le_mul ef lg lp (by linarith)) (by positivity)
    _ = C*X^(v+1) := by rw [Real.rpow_add xp v 1,Real.rpow_one]; ring

end R3.ModeratePhysicalPrice
