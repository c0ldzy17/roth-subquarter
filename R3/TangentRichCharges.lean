import R3.TangentBudget
import R3.RichEntropyPrice

/-! Transfer a weighted tangent choice's pointwise price to the rich
sampler that uses a slightly enlarged physical outer frame. -/
open Finset
namespace R3.UniformRichLens
open TangentPayment

theorem tangent_charges {G : Type*} (E N : Finset G) (B : G→ℝ)
    {P K j x b a : ℝ} (live : E.Nonempty) (nlive : N.Nonempty) (growth : N.card≤2*E.card)
    (p1 : 1≤P) (jx : 0<x) (x1 : x≤1) (j1 : 1≤j) (jP : j≤P) (jK : j≤K)
    (b0 : 0≤b) (bd : b≤a*j)
    (cost : ∀ z,(E.card:ℝ)*B z≤Real.exp (P+(samples P x j:ℝ)*(K-j)+b+Real.log 128)) :
    ∃ U Pa : ℝ, 0<U ∧ (∀ z,B z≤U) ∧ 0≤Pa ∧
      Real.log ((N.card:ℝ)*U)≤Pa ∧ Pa≤(131+a+3/x)*P*K/j := by
  let raw := P+(samples P x j:ℝ)*(K-j)+b+Real.log 128
  let U := Real.exp raw/(E.card:ℝ)
  have ee : 0<(E.card:ℝ) := by exact_mod_cast live.card_pos
  have nn : 0<(N.card:ℝ) := by exact_mod_cast nlive.card_pos
  have jp : 0<j := by linarith only [j1]
  have up : 0<U := div_pos (Real.exp_pos _) ee
  have r0 : 0≤raw := by
    dsimp [raw]
    have t := mul_nonneg (Nat.cast_nonneg (samples P x j) (α:=ℝ)) (sub_nonneg.mpr jK)
    linarith only [p1,t,b0,Real.log_nonneg (by norm_num : 1≤(128:ℝ))]
  obtain ⟨price,_⟩ := TangentBudget.general_cost p1 jx x1 j1 jP jK b0 bd
    (show raw≤P+(samples P x j:ℝ)*(K-j)+b+Real.log 128 from le_rfl)
    (show P+(samples P x j:ℝ)*(b-j)+b+Real.log 128≤_ from le_rfl)
  refine ⟨U,raw+Real.log 2,up,fun z => (le_div_iff₀ ee).mpr (by simpa [raw,mul_comm] using cost z),
    add_nonneg r0 (Real.log_nonneg (by norm_num)),?_,?_⟩
  · have ratio : (N.card:ℝ)/E.card ≤ 2 :=
      (div_le_iff₀ ee).2 (by exact_mod_cast growth)
    have charge : (N.card:ℝ)*U ≤ 2*Real.exp raw := by
      dsimp [U]
      calc
        _ = ((N.card:ℝ)/E.card)*Real.exp raw := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ratio (Real.exp_pos _).le
    have lg := Real.log_le_log (mul_pos nn up) charge
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at lg
    linarith only [lg]
  · rw [le_div_iff₀ jp] at price ⊢
    have l2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
    have h1 := mul_le_mul_of_nonneg_right l2 jp.le
    have pk := mul_le_mul_of_nonneg_right p1 (jp.le.trans jK)
    nlinarith only [price,h1,pk,jK]

end R3.UniformRichLens
