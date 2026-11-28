import R3.ActualRichWidth

/-! Convert the exact rank and horizon fees into the two polynomial inputs
for the logarithmic chart width. These scalar estimates have coefficients
independent of the current source deficit. -/
namespace R3.UniformRichLens

noncomputable def timeConst (r a m : ℝ) := 40*(1+r*(1+a*m))
noncomputable def slotConst (K m : ℝ) := 1+K*m

theorem chart_time {v L a m r b j cap : ℝ} (L1 : 1≤L) (a0 : 0≤a) (m0 : 0≤m) (r0 : 0≤r)
    (gap : max 0 v≤r*(1+b)) (bin : b≤a*j) (jc : j≤cap) (cc : cap≤m*L) :
    ((2^batches v:ℕ):ℝ)+1 ≤ timeConst r a m*L := by
  have t := (dyadic_price v).1
  have bd := bin.trans (mul_le_mul_of_nonneg_left (jc.trans cc) a0)
  have a1 : 1+b≤(1+a*m)*L := by linarith
  have bo := gap.trans (mul_le_mul_of_nonneg_left a1 r0)
  unfold timeConst
  have p : 0 ≤ r*(1+a*m)*L := by positivity
  nlinarith only [t,bo,p,L1]

theorem chart_slots {R : ℕ} {L K P cap m δ : ℝ} (L1 : 1≤L) (K0 : 0≤K) (P0 : 0≤P)
    (cap0 : 0≤cap) (m0 : 0≤m) (δsmall : δ≤1/2)
    (p : P≤L^(2+δ)) (c : cap≤m*L) (fee : (R:ℝ)≤K*P*L^δ*cap) :
    (R:ℝ)+1 ≤ slotConst K m*L^4 := by
  have L0 : 0<L := by linarith
  have f : K*P*L^δ*cap ≤ K*L^(2+δ)*L^δ*(m*L) := by gcongr
  have pow : L^(3+2*δ) ≤ L^(4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le L1 (by linarith)
  rw [show (4:ℝ)=(4:ℕ) by norm_num, Real.rpow_natCast] at pow
  have eq : K*L^(2+δ)*L^δ*(m*L) = K*m*L^(3+2*δ) := by
    rw [show 3+2*δ=(2+δ)+δ+1 by ring, Real.rpow_add L0 ((2+δ)+δ) 1,
      Real.rpow_add L0 (2+δ) δ, Real.rpow_one]
    ring
  rw [eq] at f
  have bounded := fee.trans (f.trans (mul_le_mul_of_nonneg_left pow (mul_nonneg K0 m0)))
  have big : 1≤L^4 := one_le_pow₀ L1
  unfold slotConst
  linarith

theorem rankConst_nonneg (c r : ℝ) : 0 ≤ rankConst c r := by unfold rankConst; positivity

theorem coeff_nonneg {c r a s m δ : ℝ} (a0 : 0≤a) (s0 : 0≤s) (m0 : 0≤m)
    (r0 : 0≤r) (δp : 0<δ) :
    0 ≤ RichPhysical.rankCoefficient (rankConst c r) a s r m δ := by
  unfold RichPhysical.rankCoefficient
  have base : 0≤2+r*(1+a)*m := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (rankConst_nonneg _ _) (by linarith)) (by linarith))
    (div_nonneg (Real.rpow_nonneg base _) δp.le)

end R3.UniformRichLens
