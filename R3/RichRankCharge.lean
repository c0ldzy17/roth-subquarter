import R3.RichLocalStep

/-! Reduce the entropy form of the rich rank estimate to the per-cap fee
used by the arithmetic decision. The coefficient is independent of L. -/
namespace R3.RichPhysical

noncomputable def rankCoefficient (E a s r m δ : ℝ) :=
  E*(1+a)*(1+a+s)*((2+r*(1+a)*m)^δ/δ)

/-- b is the log inverse bin density, Pₐ the new source entropy charge.
Keeping its 1/j saving is what cancels the bin factor in the raw rank. -/
theorem entropy_rank_fee {L j cap P b Pa E a s r m δ fee : ℝ}
    (L1 : 1 ≤ L) (j1 : 1 ≤ j) (jcap : j ≤ cap) (jP : j ≤ P)
    (capL : cap ≤ m*L) (b0 : 0 ≤ b) (pa0 : 0 ≤ Pa)
    (E0 : 0 ≤ E) (a0 : 0 ≤ a) (s0 : 0 ≤ s) (r0 : 0 ≤ r) (m0 : 0 ≤ m) (δ0 : 0 < δ)
    (bin : b ≤ a*j) (entropy : Pa ≤ s*P*cap/j)
    (raw : fee ≤ E*(1+b)*(1+b+Pa)*Real.log (2+r*(1+b))) :
    fee ≤ rankCoefficient E a s r m δ * P * L^δ * cap := by
  have jp : 0 < j := by linarith
  have P0 : 0 ≤ P := by linarith
  have cap0 : 0 ≤ cap := by linarith
  have jL : j ≤ m*L := jcap.trans capL
  have Ebin : 1+b ≤ (1+a)*j := by linarith
  have sq : j*j ≤ P*cap := mul_le_mul jP jcap jp.le P0
  have newP := (le_div_iff₀ jp).mp entropy
  have left : (1+b)*(1+b+Pa) ≤ (1+a)*(1+a+s)*P*cap := by
    have ineq : j*(1+b+Pa) ≤ (1+a+s)*P*cap := by
      have b' := mul_le_mul_of_nonneg_left Ebin jp.le
      have q' := mul_le_mul_of_nonneg_left sq (show 0 ≤ 1+a by linarith)
      nlinarith only [b',q',newP]
    calc
      _ ≤ ((1+a)*j)*(1+b+Pa) :=
        mul_le_mul_of_nonneg_right Ebin (by linarith)
      _ = (1+a)*(j*(1+b+Pa)) := by ring
      _ ≤ (1+a)*((1+a+s)*P*cap) :=
        mul_le_mul_of_nonneg_left ineq (by linarith)
      _ = _ := by ring
  have argPos : 0 < 2+r*(1+b) := by positivity
  have argBound : 2+r*(1+b) ≤ (2+r*(1+a)*m)*L := by
    have B := mul_le_mul_of_nonneg_left Ebin r0
    have J := mul_le_mul_of_nonneg_left jL (mul_nonneg r0 (show 0 ≤ 1+a by linarith))
    nlinarith only [B,J,L1]
  have constant0 : 0 ≤ 2+r*(1+a)*m := by positivity
  have lg : Real.log (2+r*(1+b)) ≤ ((2+r*(1+a)*m)^δ/δ)*L^δ := by
    calc
      _ ≤ (2+r*(1+b))^δ/δ := Real.log_le_rpow_div argPos.le δ0
      _ ≤ ((2+r*(1+a)*m)*L)^δ/δ :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow argPos.le argBound δ0.le) δ0.le
      _ = _ := by rw [Real.mul_rpow constant0 (show 0 ≤ L by linarith)]; ring
  have l0 : 0 ≤ Real.log (2+r*(1+b)) :=
    Real.log_nonneg (by linarith [mul_nonneg r0 (show 0 ≤ 1+b by linarith)])
  have major := mul_le_mul left lg l0
    (show 0 ≤ (1+a)*(1+a+s)*P*cap by positivity)
  refine raw.trans ?_
  calc
    _ = E*((1+b)*(1+b+Pa)*Real.log (2+r*(1+b))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left major E0
    _ = _ := by unfold rankCoefficient; ring

end R3.RichPhysical
