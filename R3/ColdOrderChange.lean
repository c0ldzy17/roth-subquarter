import R3.TangentPayment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Order changes on actual tangent energy functions selected from logarithmic level bins. -/
open Finset Filter
open scoped BigOperators
namespace R3.ColdOrderChange
open MixedMoment TangentPayment PromotionSchedule
variable {X : Type*} [Fintype X]

/-- The rounding and logarithmic bin errors are uniformly negligible on the high bins. -/
theorem eventually_bin_error (t θ : ℝ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ j : ℝ in atTop, t+2*Real.log (1+j)-Real.log (θ/2) ≤ η*j := by
  have hlog := Real.isLittleO_log_id_atTop.bound (show (0:ℝ)<η/8 by positivity)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hlog
  filter_upwards [eventually_ge_atTop (max 1 J),
    eventually_ge_atTop (2*(t-Real.log (θ/2))/η)] with j hj hc
  have jone := (le_max_left 1 J).trans hj
  have jj : J≤1+j := by linarith [(le_max_right 1 J).trans hj]
  have h := hJ (1+j) jj
  change ‖Real.log (1+j)‖ ≤ η/8 * ‖1+j‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (by linarith)] at h
  have h2 := (div_le_iff₀ hη).mp hc
  nlinarith only [h,h2,mul_nonneg hη.le (sub_nonneg.mpr jone)]

theorem bin_estimates {t a j b θ η : ℝ} (ht : 1<t) (hj : 0≤j) (ha : 0≤a)
    (low : j≤b) (bin : b≤t*(j+1)-(t-1)*a+2*Real.log (1+j)-Real.log (θ/2))
    (err : t+2*Real.log (1+j)-Real.log (θ/2)≤η*j) :
    b-j ≤ (t-1)*j+η*j ∧ (t-1)*(a-j)≤η*j ∧ b≤(t+η)*j := by
  have h := mul_nonneg (by linarith : 0≤t-1) ha
  constructor
  · nlinarith only [bin,err,h]
  constructor <;> nlinarith only [bin,err,low,h]

/-- The actual high-bin cutoff in log L eventually clears each fixed error threshold. -/
theorem high_bins_eventually (t δ J : ℝ) (ht : 0<t) (hδ : 0<δ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℝ, δ*Real.log L/(20*t)-1<j → J≤j := by
  have growth := Real.tendsto_log_atTop.eventually_ge_atTop ((J+1)*(20*t)/δ)
  filter_upwards [growth] with L h j hj
  have hl := (div_le_iff₀ hδ).mp h
  have he : J+1≤δ*Real.log L/(20*t) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hl]
  linarith

/-- A large fixed order decreases by one half, stopping at two. -/
theorem high (f g : X→ℝ) (hf : ∀ i,0≤f i) (hg : ∀ i,0≤g i)
    {W t j b G : ℝ} (hW : 0<W) (ht : 2<t) (hj : 0≤j)
    (bin : b-j≤(t-1)*j+j/16)
    (error : -(max 2 (t-1/2))*Real.log (3/4:ℝ) ≤ j/16)
    (inner : (3/4:ℝ)*Real.exp G≤W*∑ i,f i*g i)
    (slope : (1-1/(16*(max 2 (t-1/2))))*j≤G) :
    let q := max 2 (t-1/2)
    b-j+j/16 ≤ energy W (q/(q-1)) g ∨ j/4 ≤ (q-1)*energy W q f := by
  let q := max 2 (t-1/2)
  have hq : 1<q := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  rcases rich_or_cold f g hf hg hW hq (b:=b) (d:=1/16) inner slope with h|h
  · exact Or.inl (by change b-j+j/16 ≤ energy W (q/(q-1)) g; linarith only [h])
  right
  apply high_order_fallback (t:=t) hq hj (le_max_right ..) bin
  change -(q)*Real.log (3/4:ℝ)≤j/16 at error
  nlinarith only [h,error]

/-- The transition from order two to 1+c yields an actual large new moment. -/
theorem cross (f g : X→ℝ) (hf : ∀ i,0≤f i) (hg : ∀ i,0≤g i)
    {W c j b G : ℝ} (hW : 0<W) (hc : 0<c) (hc1 : c≤1) (hj : 0≤j)
    (bin : b-j≤j+c*j/16) (error : -(1+c)*Real.log (3/4:ℝ)≤c*j/16)
    (inner : (3/4:ℝ)*Real.exp G≤W*∑ i,f i*g i) (slope : (1-c/16)*j≤G) :
    b-j+c*j/16 ≤ energy W ((1+c)/c) g ∨ j/2 ≤ energy W (1+c) f := by
  rcases rich_or_cold f g hf hg hW (by linarith : 1<1+c) (b:=b) (d:=c/16) inner slope with h|h
  · exact Or.inl (by convert h using 2 <;> ring_nf)
  right
  apply cross_order_fallback hc hc1 hj bin
  ring_nf at h ⊢
  nlinarith only [h,error]

/-- At fixed order 1+c the genuine new strength multiplies by at least 1/(4c). -/
theorem small (f g : X→ℝ) (hf : ∀ i,0≤f i) (hg : ∀ i,0≤g i)
    {W c j b G a : ℝ} (hW : 0<W) (hc : 0<c) (hc1 : c≤1/16) (hj : 0≤j)
    (old : a≤(4/3)*j) (bin : b-j≤c*j+c*j/16)
    (error : -(1+c)*Real.log (3/4:ℝ)≤c*j/16)
    (inner : (3/4:ℝ)*Real.exp G≤W*∑ i,f i*g i) (slope : (1-(1/2:ℝ))*j≤G) :
    b-j+c*j/16 ≤ energy W ((1+c)/c) g ∨ (1/(4*c))*a ≤ energy W (1+c) f := by
  rcases rich_or_cold f g hf hg hW (by linarith : 1<1+c) (b:=b) (d:=c/16) inner slope with h|h
  · exact Or.inl (by convert h using 2 <;> ring_nf)
  right
  apply small_order_fallback hc hc1 hj old bin
  ring_nf at h ⊢
  nlinarith only [h,error]

end R3.ColdOrderChange
