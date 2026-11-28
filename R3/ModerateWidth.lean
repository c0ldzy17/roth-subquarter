import R3.ModerateEnvelope
import R3.WindowPrice

/-! Logarithmic width accounting using a common parent of positive rank.
Polynomial scale estimates include the preliminary and final shell costs. -/
namespace R3.ModerateTrial
open PhysicalChart FinePhysicalShell WeightedWindow
variable {n : ℕ}

noncomputable def constRadius : ℝ := 251904*(64*(1+Real.pi))

theorem small_cost (F : Frame n) (m : ℕ) :
    (narrowCost F.rank (RichAnchor.scale F m):ℝ) ≤ 24000000000000*((F.rank:ℝ)+2)^2*(1+m) := by
  unfold narrowCost bandSteps RichAnchor.scale scaleDiv
  push_cast
  nlinarith [(Nat.cast_nonneg F.rank : (0:ℝ)≤F.rank),(Nat.cast_nonneg m : (0:ℝ)≤m),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) F.rank) (Nat.cast_nonneg (α:=ℝ) m)]

theorem exact_width [NeZero n] (parent sample S V : Frame n) (R m : ℕ) {e : ℝ}
    (he : 0<e) (he1 : e≤1) (pr : sample.rank=parent.rank) (sr : S.rank=parent.rank)
    (base : sample.logWidth≤parent.logWidth+150*Real.log ((parent.rank:ℝ)+2))
    (ar : S.radius=sample.radius/(narrowCost S.rank (RichAnchor.scale sample m):ℝ))
    (rank : V.rank≤parent.rank+R)
    (rad : V.radius=min (S.radius/(PhaseFrame.divisor S.rank R (tolerance e):ℝ))
      (PhaseFrame.newRadius (tolerance e) R)/2) :
    V.logWidth≤parent.logWidth+154*Real.log ((parent.rank:ℝ)+2)+Real.log 24000000000000+
      Real.log (1+(m:ℝ))+2*Real.log ((R:ℝ)+1)+Real.log constRadius+Real.log (1/e) := by
  have eq : S.rank=sample.rank := sr.trans pr.symm
  have prc : 0<(narrowCost sample.rank (RichAnchor.scale sample m):ℝ) := by
    exact_mod_cast (show 0<narrowCost sample.rank (RichAnchor.scale sample m) by
      have h := RichAnchor.scale_pos sample m; unfold narrowCost bandSteps; positivity)
  have a : S.logWidth=sample.logWidth+Real.log (narrowCost sample.rank (RichAnchor.scale sample m):ℝ) := by
    unfold Frame.logWidth
    rw [ar,eq,div_div_eq_mul_div,←div_mul_eq_mul_div,Real.log_mul
      (div_pos (by positivity) sample.radius_pos).ne' prc.ne']
  rw [pr] at a
  have c := Real.log_le_log prc (small_cost sample m)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,pr] at c
  have h := width_price S V R he he1 (sr ▸ rank) rad
  have cf : 0<constRadius := by unfold constRadius; positivity
  have eqf : widthFactor S.rank R e = ((constRadius*((parent.rank:ℝ)+2)^2)*((R:ℝ)+1))*(1/e) := by
    unfold widthFactor constRadius; rw [sr]; ring
  rw [eqf,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul cf.ne' (by positivity),Real.log_pow] at h
  push_cast at c h
  linarith only [h,a,base,c]

noncomputable def widthPrice (C t q : ℝ) : ℝ :=
  156 + Real.log 24000000000000 + Real.log constRadius + 4*Real.log C+2*q+t

/-- Under polynomial scale control this is already linear in the geometric
logarithm. The arithmetic iteration allows its square. -/
theorem pay_width (parent V : Frame n) (m R : ℕ) {L C e t q : ℝ}
    (d1 : 1≤parent.rank) (l2 : 2≤L) (c1 : 1≤C) (he : 0<e) (ht : 0≤t) (hq : 0≤q)
    (hm : 1+(m:ℝ)≤C*L) (hr : (R:ℝ)+1≤C*L^q) (herr : 1/e≤C*L^t)
    (raw : V.logWidth≤parent.logWidth+154*Real.log ((parent.rank:ℝ)+2)+Real.log 24000000000000+
      Real.log (1+(m:ℝ))+2*Real.log ((R:ℝ)+1)+Real.log constRadius+Real.log (1/e)) :
    V.logWidth≤parent.logWidth+widthPrice C t q*Real.log (2+(parent.rank:ℝ)*L)^2 := by
  let X := 2+(parent.rank:ℝ)*L
  have dr : (1:ℝ)≤parent.rank := by exact_mod_cast d1
  have lp : 0<L := by linarith
  have cp : 0<C := by linarith
  have c0 := Real.log_nonneg c1
  have rr : 1 ≤ Real.log X := by
    have lower : 4≤X := by dsimp [X]; nlinarith only [l2,mul_le_mul_of_nonneg_right dr lp.le]
    have log4 := Real.log_le_log (by norm_num : (0:ℝ)<4) lower
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at log4
    norm_num only [Nat.cast_ofNat] at log4
    linarith only [Real.log_two_gt_d9,log4]
  have lc := Real.log_le_log lp (show L≤X by dsimp [X]; nlinarith only [mul_le_mul_of_nonneg_right dr lp.le])
  have dc := Real.log_le_log (by positivity : 0<(parent.rank:ℝ)+2) (show (parent.rank:ℝ)+2≤X by
    dsimp [X]; nlinarith only [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) parent.rank), dr])
  have lm := Real.log_le_log (by positivity : (0:ℝ)<1+m) hm
  have lr := Real.log_le_log (by positivity : (0:ℝ)<(R:ℝ)+1) hr
  have le := Real.log_le_log (by positivity : (0:ℝ)<1/e) herr
  rw [Real.log_mul cp.ne' lp.ne'] at lm
  rw [Real.log_mul cp.ne' (Real.rpow_pos_of_pos lp _).ne',Real.log_rpow lp] at lr le
  have cfr : 1≤constRadius := by unfold constRadius; nlinarith [Real.pi_pos]
  have cl : 0≤Real.log 24000000000000 := Real.log_nonneg (by norm_num)
  have cr := Real.log_nonneg cfr
  let a := Real.log 24000000000000+Real.log constRadius+4*Real.log C
  have ap : 0≤a := by dsimp [a]; linarith
  have r1 : 0≤widthPrice C t q := by unfold widthPrice; linarith
  have charged : V.logWidth≤parent.logWidth+(widthPrice C t q)*Real.log X := by
    unfold widthPrice
    have est := mul_le_mul_of_nonneg_left rr ap
    dsimp only [a] at est
    nlinarith only [raw,dc,lm,lr,le,est,lc,rr,mul_le_mul_of_nonneg_left lc ht,
      mul_le_mul_of_nonneg_left lc hq]
  exact charged.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (show Real.log X≤Real.log X^2 by nlinarith only [rr,sq_nonneg (Real.log X-1)]) r1) _)

end R3.ModerateTrial
