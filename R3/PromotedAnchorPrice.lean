import R3.ModerateExit

/-! Shrinking the current carrier to a common anchor is priced independently
of the number of preceding cold or rich updates. -/
namespace R3.PromotedModerate
open PhysicalChart FinePhysicalShell ModerateTrial
variable {n : ℕ} [NeZero n]

theorem anchor_width (C S : Frame n) (m : ℕ) {L K : ℝ} (k1 : 1≤K) (l2 : 2≤L)
    (d1 : 1≤C.rank) (h : (1:ℝ)+m≤K*L)
    (rank : S.rank=C.rank)
    (rad : S.radius=C.radius/(narrowCost S.rank (RichAnchor.scale C m):ℝ)) :
    S.logWidth≤C.logWidth+widthPrice K 0 0*Real.log (2+(C.rank:ℝ)*L)^2 := by
  have dp : 0<(narrowCost C.rank (RichAnchor.scale C m):ℝ) := by
    exact_mod_cast (show 0<narrowCost C.rank (RichAnchor.scale C m) by
      have h := RichAnchor.scale_pos C m; unfold narrowCost bandSteps; positivity)
  have eq : S.logWidth=C.logWidth+Real.log (narrowCost C.rank (RichAnchor.scale C m):ℝ) := by
    unfold Frame.logWidth
    rw [rad,rank,div_div_eq_mul_div,←div_mul_eq_mul_div,
      Real.log_mul (div_pos (by positivity) C.radius_pos).ne' dp.ne']
  have c:=Real.log_le_log dp (small_cost C m)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow] at c
  apply pay_width C S m 0 d1 l2 k1 (e:=1) (by norm_num)
    (le_refl 0) (le_refl 0) h (by simpa using k1) (by simpa using k1)
  have rc : 1≤constRadius := by unfold constRadius; nlinarith [Real.pi_pos]
  have lc:=Real.log_nonneg rc
  have d := Real.log_nonneg (show (1:ℝ)≤(C.rank:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) C.rank])
  norm_num only [Nat.cast_zero,zero_add,Real.log_one,mul_zero,one_div,inv_one,add_zero,Nat.cast_ofNat] at * 
  linarith only [c,eq,lc,d]

theorem trial_count {L : ℝ} (l2 : 2≤L) :
    (ModerateTrialSelection.length L:ℝ)≤9*L := by
  have lp : 0<L := by linarith
  obtain ⟨jp,_,js⟩ := ModerateTrialSelection.length_spec lp.le
  have el := Real.log_le_sub_one_of_pos (by positivity : 0<2*(2+L))
  have ll : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have pr := (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
    (show (ModerateTrialSelection.length L:ℝ)-1 < Real.log (2*(2+L))/Real.log 2 by linarith only [js])
  have ml := mul_le_mul_of_nonneg_left ll (show 0≤(ModerateTrialSelection.length L:ℝ)-1 by
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤ModerateTrialSelection.length L from jp)))
  nlinarith only [pr,ml,el,l2]

end R3.PromotedModerate
