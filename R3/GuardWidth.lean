import R3.ActualRichWidth

/-! Logarithmic price for any predetermined per-step support guard. -/
namespace R3.UniformRichLens
open PhysicalChart (Frame State)
open FinePhysicalShell
variable {n : ℕ} [NeZero n]

theorem guard_width (s : State n) (C C' : Frame n) (J : ℕ) (jp : 0<J)
    {p h : ℝ} (ranks : C.rank=s.frame.rank) (rank : C'.rank=C.rank) (h0 : 0≤h)
    (old : C.logWidth≤s.frame.logWidth+p*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2)
    (time : Real.log (J:ℝ)≤h*Real.log (2+s.profile.rank*(2+s.profile.deficit)))
    (rad : C'.radius=C.radius/(narrowCost C.rank J:ℝ)) :
    C'.logWidth ≤ s.frame.logWidth+(p+2*(h+22))*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 := by
  let X := 2+s.profile.rank*(2+s.profile.deficit)
  have dp := s.profile.deficit_nonneg
  have rp := s.profile.rank_nonneg
  have hi : 2+(C.rank:ℝ)≤X := by
    rw [ranks]; change 2+s.profile.rank≤2+s.profile.rank*(2+s.profile.deficit)
    nlinarith only [rp,mul_nonneg rp dp]
  have arg : (2:ℝ)≤X := by linarith only [hi,Nat.cast_nonneg C.rank (α:=ℝ)]
  have l2 := Real.log_le_log (by norm_num : 0<(2:ℝ)) arg
  have lfloor : 1/2≤Real.log X := by linarith only [l2,Real.log_two_gt_d9]
  have lgd := Real.log_le_log (by positivity : 0<(C.rank:ℝ)+1)
    (show (C.rank:ℝ)+1≤X by linarith only [hi])
  have lconst : Real.log 2000000 ≤ 21*Real.log 2 := by
    have hh := Real.log_le_log (by norm_num : 0<(2000000:ℝ)) (by norm_num : (2000000:ℝ)≤2^21)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have jr : 0<(J:ℝ) := by exact_mod_cast jp
  have step : (narrowCost C.rank J:ℝ)=2000000*((C.rank:ℝ)+1)*J := by
    dsimp [narrowCost,bandSteps]; push_cast; ring
  have pay : C'.logWidth=C.logWidth+Real.log 2000000+Real.log ((C.rank:ℝ)+1)+Real.log (J:ℝ) := by
    unfold Frame.logWidth
    rw [rank,rad,step,div_div_eq_mul_div,mul_div_right_comm,
      Real.log_mul (div_pos (by positivity) C.radius_pos).ne' (by positivity),
      Real.log_mul (by positivity) jr.ne',Real.log_mul (by norm_num) (by positivity)]
    ring
  have square : Real.log X≤2*Real.log X^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lfloor) (show 0≤Real.log X by linarith only [lfloor])]
  have up := mul_le_mul_of_nonneg_left square (show 0≤h+22 by linarith only [h0])
  change _≤s.frame.logWidth+(p+2*(h+22))*Real.log X^2
  change C.logWidth≤s.frame.logWidth+p*Real.log X^2 at old
  change Real.log (J:ℝ)≤h*Real.log X at time
  nlinarith only [old,up,lgd,time,pay,lconst,l2]

end R3.UniformRichLens
