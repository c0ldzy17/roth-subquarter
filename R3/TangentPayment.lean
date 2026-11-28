import R3.MixedMoment
import R3.PromotionSchedule

/-! Explicit integral batch choices, both tangent prices and the conjugate-order dichotomy. -/
open Finset
open scoped BigOperators
namespace R3.TangentPayment
open MixedMoment
variable {X : Type*} [Fintype X]

noncomputable def samples (P x j : ℝ) : ℕ := ⌈(P+Real.log 2)/(x*j)⌉₊

theorem sample_bounds {P x j : ℝ} (hP : 0≤P) (hx : 0<x) (hj : 0<j) :
    0 < samples P x j ∧ P+Real.log 2 ≤ (samples P x j:ℝ)*(x*j) ∧
    (samples P x j:ℝ) < (P+Real.log 2)/(x*j)+1 := by
  have hp : 0<P+Real.log 2 := add_pos_of_nonneg_of_pos hP (Real.log_pos (by norm_num))
  have den := mul_pos hx hj
  exact ⟨Nat.ceil_pos.mpr (div_pos hp den), (div_le_iff₀ den).mp (Nat.le_ceil _),
    Nat.ceil_lt_add_one (div_nonneg hp.le den.le)⟩

theorem selected_slope (w F : X→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤F i)
    (live : ∃ i,0<w i ∧ 0<F i) (total : ∑ i,w i=1)
    {P x j : ℝ} (hP : 0≤P) (hx : 0<x) (hj : 0<j)
    (floor : ∀ p : ℕ, 0<p → (p:ℝ)*j-P-Real.log 2 ≤ Real.log (moment w F p)) :
    (1-x)*j ≤ slope w F (samples P x j) := by
  let p := samples P x j
  obtain ⟨pos,round,_⟩ := sample_bounds hP hx hj
  have sec := secant_le_slope w F hw hf live total p
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast pos : (0:ℝ)<p)).mp
  have h := floor p pos
  change P+Real.log 2≤(p:ℝ)*(x*j) at round
  nlinarith only [h,round,sec]

/-- Using the cap on F once, at the subsequent slope, suffices to price
both selected tangent laws. This retains the vital subtraction of p*j. -/
theorem log_tilt_fee (w F : X→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤F i)
    (live : ∃ i,0<w i ∧ 0<F i) {P j b : ℝ} (p : ℕ)
    (cap : ∀ i,F i≤Real.exp b) (gp : 0≤slope w F p)
    (floor : (p:ℝ)*j-P-Real.log 2≤Real.log (moment w F p)) :
    Real.log (moment w F (p+2)/(moment w F (p+1))^2) ≤
      P+Real.log 2-(p:ℝ)*j+b := by
  have hp := moment_pos w F hw hf live
  have up := slope_upper w F hw hf live cap (p+1)
  rw [Real.log_exp] at up
  rw [Real.log_div (hp _).ne' (pow_ne_zero _ (hp _).ne'),Real.log_pow]
  unfold MixedMoment.slope at gp up
  change Real.log (moment w F (p+2))-Real.log (moment w F (p+1))≤b at up
  norm_num only [Nat.cast_ofNat] at *
  linarith

/-- Converts the tuple-level multiplicative upper bounds into actual log-density prices. -/
theorem tangent_cost {E M P j b cap : ℝ} {p : ℕ} (hE : 0<E) (hM : 0<M)
    (raw : E ≤ 64*Real.exp ((p:ℝ)*cap)*M)
    (tilt : Real.log M ≤ P+Real.log 2-(p:ℝ)*j+b) :
    Real.log E ≤ P+(p:ℝ)*(cap-j)+b+Real.log 128 := by
  have h := Real.log_le_log hE raw
  rw [Real.log_mul (mul_pos (by norm_num) (Real.exp_pos _)).ne' hM.ne',
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
  have co : Real.log 128=Real.log 64+Real.log 2 := by
    rw [←Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith only [h,tilt,co]

/-- A raw selected inner product implies either the rich test or a lower bound
on the *actual* new convolution energy at order q. -/
theorem rich_or_cold (f g : X→ℝ) (hf : ∀ i,0≤f i) (hg : ∀ i,0≤g i)
    {W q x j b d G : ℝ} (hW : 0<W) (hq : 1<q)
    (inner : (3/4:ℝ)*Real.exp G ≤ W*∑ i,f i*g i)
    (slope : (1-x)*j≤G) :
    b-j+d*j ≤ energy W (q/(q-1)) g ∨
      q*(1-x)*j-(b-j)-d*j+q*Real.log (3/4:ℝ) ≤ (q-1)*energy W q f := by
  by_cases h : b-j+d*j ≤ energy W (q/(q-1)) g
  · exact Or.inl h
  right
  have hp : 0<W*∑ i,f i*g i :=
    (mul_pos (by norm_num) (Real.exp_pos _)).trans_le inner
  have he := log_inner_le_energies f g hW ((Real.holderConjugate_iff_eq_conjExponent hq).2 rfl)
    hf hg (pos_of_mul_pos_right hp hW.le)
  have hlog := Real.log_le_log (mul_pos (by norm_num) (Real.exp_pos _)) inner
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
  have lp : 0≤q := by linarith
  nlinarith only [he, not_le.mp h, mul_le_mul_of_nonneg_left hlog lp,
    mul_le_mul_of_nonneg_left slope lp]

end R3.TangentPayment
