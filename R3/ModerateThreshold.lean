import R3.ModerateSeed

/-! Fixed successful mark probabilities enter every positive-slack
moderate budget once the parent density is sufficiently small. -/
namespace R3.ModerateSeed
open PhysicalChart

noncomputable def threshold (v : ℝ) : ℝ := Real.exp (-(32768:ℝ)^(1/v))

theorem threshold_pos (v : ℝ) : 0<threshold v := Real.exp_pos _

theorem constant_mass {N : ℕ} (s : State (2*N+1)) {v : ℝ} (hv : 0<v)
    (sparse : s.density<threshold v) :
    (1/128:ℝ)*(2+s.profile.deficit)^(-v) ≤ 1/4194304 := by
  have h := Real.log_lt_log s.density_pos sparse
  unfold threshold at h
  rw [Real.log_exp] at h
  have l : (32768:ℝ)^(1/v)≤2+s.profile.deficit := by
    change _≤2+Real.log s.density⁻¹
    rw [Real.log_inv]
    linarith only [h]
  have pow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ)≤32768) _) l hv.le
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤32768),one_div,inv_mul_cancel₀ hv.ne',Real.rpow_one] at pow
  have p : 0<2+s.profile.deficit := by linarith [s.profile.deficit_nonneg]
  rw [Real.rpow_neg p.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos p _)]
  linarith only [pow]

theorem contrast_33 : Real.exp (Real.log (17/16:ℝ)/2) ≤ 33/32 := by
  have sq : (Real.exp (Real.log (17/16:ℝ)/2))^2 = 17/16 := by
    rw [sq,←Real.exp_add,add_halves,Real.exp_log (by norm_num)]
  nlinarith only [sq,Real.exp_pos (Real.log (17/16:ℝ)/2)]

end R3.ModerateSeed
