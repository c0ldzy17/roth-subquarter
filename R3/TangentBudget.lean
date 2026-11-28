import R3.ColdOrderChange

/-! Tangent law prices across both the bounded-order preparation and repeated 1+c stages. -/
open Filter
namespace R3.TangentBudget
open TangentPayment

theorem sample_cost {P x j : ℝ} (hp : 1≤P) (hx : 0<x) (hx' : x≤1)
    (hj : 0<j) (hjP : j≤P) :
    (samples P x j:ℝ)*j ≤ (3/x)*P := by
  have hs := (sample_bounds (by linarith : 0≤P) hx hj).2.2
  have low : (samples P x j:ℝ)-1 ≤ (P+Real.log 2)/(x*j) := by linarith
  have mult := (le_div_iff₀ (mul_pos hx hj)).mp low
  have hxj := mul_le_mul_of_nonneg_right hx' hj.le
  have log2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  calc
    _ ≤ 3*P/x := (le_div_iff₀ hx).2 (by nlinarith only [mult,hxj,hjP,log2,hp])
    _ = _ := by ring

/-- The large-order price scales as P*K/j on the wide law and merely O(P) on
the replacement narrow law. All constants are independent of the level height. -/
theorem general_cost {P K x j b D Pa Pt : ℝ}
    (hp : 1≤P) (hx : 0<x) (hx' : x≤1) (hj : 1≤j) (hjP : j≤P) (hjK : j≤K)
    (b0 : 0≤b) (bd : b≤D*j)
    (wide : Pa≤P+(samples P x j:ℝ)*(K-j)+b+Real.log 128)
    (narrow : Pt≤P+(samples P x j:ℝ)*(b-j)+b+Real.log 128) :
    Pa ≤ (130+D+3/x)*P*K/j ∧ Pt≤ (130+D+3*D/x)*P := by
  have jp : 0<j := by linarith
  have d0 : 0≤D := nonneg_of_mul_nonneg_left (b0.trans bd) jp
  have cost := sample_cost hp hx hx' jp hjP
  have hlog : Real.log 128≤127 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(128:ℝ))]
  let m : ℝ := samples P x j
  have m0 : 0≤m := Nat.cast_nonneg _
  have dP := (bd.trans (mul_le_mul_of_nonneg_left hjP d0))
  have base : P+b+Real.log 128≤(130+D)*P := by linarith
  have hwide : Pa≤(130+D)*P + m*K := by
    nlinarith only [wide,base,mul_nonneg m0 jp.le]
  have hnarrow : Pt≤(130+D)*P + m*b := by
    nlinarith only [narrow,base,mul_nonneg m0 jp.le]
  have fac : 0≤(130+D)*P := mul_nonneg (by linarith) (by linarith)
  constructor
  · apply (le_div_iff₀ jp).2
    have h1 := mul_le_mul_of_nonneg_right hwide jp.le
    have h2 := mul_le_mul_of_nonneg_left hjK fac
    have h3 := mul_le_mul_of_nonneg_right cost (jp.le.trans hjK)
    change m*j≤_ at cost
    change (m*j)*K≤_ at h3
    nlinarith only [h1,h2,h3]
  · have h1 := mul_le_mul_of_nonneg_left bd m0
    have h2 := mul_le_mul_of_nonneg_right cost d0
    change m*j*D≤_ at h2
    rw [show (3*D/x)=(3/x)*D by ring]
    nlinarith only [hnarrow,h1,h2]

/-- The small-order repeat costs only a factor 1+3c, including the integer
rounding of the selected tuple length and its logarithmic overhead. -/
theorem small_cost {P j b c Pt : ℝ} (hp : 0≤P) (hj : 0<j) (hc : 0<c)
    (size : 2*Real.log 2+j≤P/4)
    (lower : b-j ≤ c*j+c*j/16)
    (error : b+Real.log 128≤c*P/4)
    (narrow : Pt≤P+(samples P (1/2) j:ℝ)*(b-j)+b+Real.log 128) :
    Pt≤(1+3*c)*P := by
  let m := samples P (1/2) j
  have hs := (sample_bounds hp (by norm_num : (0:ℝ)<1/2) hj).2.2
  have h1 : ((m:ℝ)-1)*(1/2*j)≤P+Real.log 2 := by
    apply (le_div_iff₀ (by positivity)).mp
    change ((samples P (1/2) j:ℝ)-1) ≤ _
    linarith only [hs]
  apply PromotionSchedule.small_order_budget (j:=j) (b:=b) hc.le (Nat.cast_nonneg m) hp (by linarith only [h1,size])
    (by linarith only [lower]) error
  linarith only [narrow]

/-- A quadratic initial entropy reserve dominates every linear-in-L error, uniformly
over the entire permitted range of high bins. -/
theorem eventually_overhead {c D : ℝ} (hc : 0<c) (hD : 0≤D) :
    ∀ᶠ L : ℝ in atTop, ∀ P j b : ℝ, L^2≤P → j≤L → b≤D*j →
      2*Real.log 2+j≤P/4 ∧ b+Real.log 128≤c*P/4 := by
  filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop (4*(D+128)/c)]
    with L hL he P j b hp hj hb
  have cc := (div_le_iff₀ hc).mp he
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have l128 := Real.log_le_sub_one_of_pos (by norm_num : 0<(128:ℝ))
  have pos : 0≤L := by linarith
  constructor
  · nlinarith only [l2,hL,hp,hj,mul_nonneg (sub_nonneg.mpr hL) pos]
  · have r := mul_le_mul_of_nonneg_right cc pos
    have s := mul_le_mul_of_nonneg_left hp hc.le
    nlinarith only [hb,mul_le_mul_of_nonneg_left hj hD,l128,r,s,hL]

end R3.TangentBudget
