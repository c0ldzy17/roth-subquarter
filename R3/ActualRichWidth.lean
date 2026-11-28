import R3.GuardedRichRestart
import R3.ActualRichRank

/-! The explicit radius of the produced rich frame converts to the
logarithmic-squared width charge of the physical density-increment theorem.
An independently reserved guard can be paid by the old narrow frame. -/
namespace R3.UniformRichLens
open PhysicalChart (Frame State)
variable {n : ℕ} [NeZero n]

theorem factor_le (C : Frame n) (b R : ℕ) :
    radiusFactor C b R ≤ (10:ℝ)^26*((C.rank:ℝ)+2)^4*
      (((2^b:ℕ):ℝ)+1)*((R:ℝ)+1) := by
  let d : ℝ := C.rank
  let t : ℝ := (2^b:ℕ)
  let r : ℝ := R
  have d0 : 0≤d := Nat.cast_nonneg _
  have t0 : 0≤t := Nat.cast_nonneg _
  have r0 : 0≤r := Nat.cast_nonneg _
  dsimp [radiusFactor,FinePhysicalShell.narrowCost,FinePhysicalShell.bandSteps,
    RichAnchor.scale,FinePhysicalShell.scaleDiv,WeightedWindow.widthFactor]
  push_cast
  have p : 0≤(d+1)*(d+2)^3*(6*t+4)*(r+1) := by positivity
  have π := mul_le_mul_of_nonneg_right Real.pi_lt_four.le p
  have td := mul_nonneg (show 0 ≤ d+2-(d+1) by linarith) (show 0≤(d+2)^3*(6*t+4)*(r+1) by positivity)
  have tt := mul_nonneg (show 0 ≤ 6*(1+t)-(6*t+4) by linarith)
    (show 0 ≤ (d+2)^4*(r+1) by positivity)
  change _ ≤ (10:ℝ)^26*(d+2)^4*((2:ℝ)^b+1)*(r+1)
  have tr : (2:ℝ)^b = t := by dsimp [t]; norm_cast
  simp only [tr]
  change 4*(500000*(d+1))*((6*t+4)*(2000000*(d+2)))*
    (251904*(64*(1+Real.pi))*(d+2)^2*(r+1)/(1/32)) ≤ _
  nlinarith only [π,p,td,tt,show 0≤(d+2)^4*(1+t)*(r+1) by positivity]

noncomputable def widthConst (At Ar : ℝ) := 4*Real.log ((10:ℝ)^26*At*Ar^2)+26

set_option maxHeartbeats 1200000 in
/-- Exact rank and smoothing horizons of polynomial size cost the width
target on any parent of positive rank. -/
theorem width_charge (s : State n) (C V : Frame n) (b R : ℕ)
    {A₀ At Ar : ℝ} (at1 : 1≤At) (ar1 : 1≤Ar)
    (rank1 : 1≤s.frame.rank) (oldRank : C.rank=s.frame.rank)
    (bill : frameBill C b R V)
    (old : C.logWidth ≤ s.frame.logWidth+
      A₀*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2)
    (time : ((2^b:ℕ):ℝ)+1 ≤ At*(2+s.profile.deficit))
    (slots : (R:ℝ)+1 ≤ Ar*(2+s.profile.deficit)^4) :
    V.logWidth ≤ s.frame.logWidth+
      (A₀+widthConst At Ar)*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 := by
  let L := 2+s.profile.deficit
  let d : ℝ := s.frame.rank
  let X := 2+d*L
  let K := (10:ℝ)^26*At*Ar^2
  have lp : 1≤L := by dsimp [L]; linarith [s.profile.deficit_nonneg]
  have dp : 1≤d := by dsimp [d]; exact_mod_cast rank1
  have arg : 2≤X := by dsimp [X]; nlinarith [mul_nonneg (show 0≤d by linarith) (show 0≤L by linarith)]
  have dl : d+2 ≤ X := by dsimp [X]; nlinarith [mul_nonneg (show 0≤d by linarith) (sub_nonneg.mpr lp)]
  have lx : L≤X := by dsimp [X]; nlinarith [mul_nonneg (sub_nonneg.mpr dp) (show 0≤L by linarith)]
  have xp : 0<X := by linarith
  have powd := pow_le_pow_left₀ (show 0≤d+2 by linarith) dl 4
  have powl := pow_le_pow_left₀ (show 0≤L by linarith) lx 4
  have t : ((2^b:ℕ):ℝ)+1 ≤ At*X := time.trans (mul_le_mul_of_nonneg_left lx (by linarith))
  have r : (R:ℝ)+1 ≤ Ar*X^4 := slots.trans (mul_le_mul_of_nonneg_left powl (by linarith))
  have cap := bill.2.2.2.trans (factor_le C b R)
  rw [oldRank] at cap
  have pp := WeightedWindow.rank_price C V R bill.2.1
  have h1 : (2+(V.rank:ℝ))/(2+(C.rank:ℝ)) * (C.radius/V.radius) ≤ K*X^13 := calc
    _ ≤ ((R:ℝ)+1)*((10:ℝ)^26*(d+2)^4*(((2^b:ℕ):ℝ)+1)*((R:ℝ)+1)) :=
      mul_le_mul pp cap (div_nonneg C.radius_pos.le V.radius_pos.le) (by positivity)
    _ ≤ (Ar*X^4)*((10:ℝ)^26*X^4*(At*X)*(Ar*X^4)) := by
      gcongr
    _ = _ := by dsimp [K]; ring
  have vpos : 0 < 2+(V.rank:ℝ) := by positivity
  have cpos : 0 < 2+(C.rank:ℝ) := by positivity
  have kp : 0<K := by dsimp [K]; positivity
  have logp := Real.log_le_log (mul_pos (div_pos vpos cpos) (div_pos C.radius_pos V.radius_pos)) h1
  rw [Real.log_mul (div_pos vpos cpos).ne' (div_pos C.radius_pos V.radius_pos).ne',
    Real.log_div vpos.ne' cpos.ne',Real.log_div C.radius_pos.ne' V.radius_pos.ne',
    Real.log_mul kp.ne' (pow_pos xp _).ne',Real.log_pow] at logp
  have inc : V.logWidth ≤ C.logWidth+Real.log K+13*Real.log X := by
    unfold Frame.logWidth
    rw [Real.log_div vpos.ne' V.radius_pos.ne',Real.log_div cpos.ne' C.radius_pos.ne']
    norm_num1 at logp
    linarith
  have oneK : 1≤K := by
    dsimp [K]
    have h : 1≤At*Ar^2 := one_le_mul_of_one_le_of_one_le at1 (one_le_pow₀ ar1)
    nlinarith only [h]
  have k0 := Real.log_nonneg oneK
  have ll : 1/2≤Real.log X := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) arg,Real.log_two_gt_d9]
  have one : 1 ≤ 4*(Real.log X)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ll) (show 0≤Real.log X+1/2 by linarith only [ll])]
  have bnd := mul_le_mul_of_nonneg_right one k0
  have lin : Real.log X ≤ 2*(Real.log X)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ll) (show 0≤Real.log X by linarith only [ll])]
  change C.logWidth ≤ s.frame.logWidth+A₀*Real.log X^2 at old
  change V.logWidth ≤ s.frame.logWidth+(A₀+(4*Real.log K+26))*Real.log X^2
  nlinarith only [inc,old,bnd,lin]

end R3.UniformRichLens
