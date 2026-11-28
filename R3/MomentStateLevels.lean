import R3.LocalMomentLevels
import R3.ColdOrderChange
import R3.RealShiftLaw

/-! Use the logarithmic moment of an arbitrary physical probability law directly
to select moderate or high bins, with constants uniform over all attained strengths. -/
open Finset Filter
open scoped BigOperators
namespace R3.MomentStateLevels
open RealShiftLaw MixedMoment
variable {X : Type*} [Fintype X]

theorem moment_identity (p : Law X) {W t : ℝ} (hw : 0<W) (ht : 1<t) :
    ∑ x,(W*p.val x)^t = W*Real.exp ((t-1)*energy W t p.val) := by
  have hn : (∑ x,p.val x)≠0 := p.total.trans_ne one_ne_zero
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hp := lt_of_le_of_ne (p.nonneg x) (Ne.symm hx)
  have hpos : 0<∑ x,(p.val x)^t := sum_pos' (fun i _=> Real.rpow_nonneg (p.nonneg i) _)
    ⟨x,mem_univ _,Real.rpow_pos_of_pos hp _⟩
  rw [energy_expand hw ht hpos,Real.exp_add, Real.exp_log hpos, mul_comm (t-1), ←Real.rpow_def_of_pos hw]
  simp_rw [Real.mul_rpow hw.le (p.nonneg _),←mul_sum]
  have ee : W^t = W*W^(t-1) := by
    calc
      _ = W^(1+(t-1)) := by ring_nf
      _ = _ := by rw [Real.rpow_add hw,Real.rpow_one]
  rw [ee]
  ring

theorem energy_cap (p : Law X) {W t K : ℝ} (hw : 0<W) (ht : 1<t)
    (cap : ∀ x, W*p.val x≤Real.exp K) : energy W t p.val≤K := by
  have term (x:X) : (W*p.val x)^t ≤ W*p.val x*Real.exp ((t-1)*K) := by
    let a := W*p.val x
    have ha : 0≤a := mul_nonneg hw.le (p.nonneg x)
    by_cases h0 : a=0
    · change a^t ≤ a*_
      simp [h0, Real.zero_rpow (by linarith : t≠0)]
    have hh := Real.rpow_le_rpow ha (cap x) (show 0≤t-1 by linarith)
    rw [←Real.exp_mul] at hh
    have he : a^t = a*a^(t-1) := by
      calc
        _ = a^(1+(t-1)) := by ring_nf
        _ = _ := by rw [Real.rpow_add (lt_of_le_of_ne ha (Ne.symm h0)),Real.rpow_one]
    change a^t≤a*_
    rw [he,mul_comm (t-1) K]
    exact mul_le_mul_of_nonneg_left hh ha
  have hsum := sum_le_sum (s:=(univ:Finset X)) (fun x _ => term x)
  rw [moment_identity p hw ht, ←sum_mul, ←mul_sum, p.total, mul_one] at hsum
  have h := Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hw).mp hsum)
  exact (mul_le_mul_iff_right₀ (by linarith : 0<t-1)).mp h

noncomputable def fraction (t a₀ : ℝ) : ℝ := (1-Real.exp (-((t-1)*a₀/2)))/4

theorem fraction_pos {t a₀ : ℝ} (ht : 1<t) (ha : 0<a₀) : 0<fraction t a₀ := by
  unfold fraction
  have h : -((t-1)*a₀/2)<0 := by nlinarith [mul_pos (sub_pos.mpr ht) ha]
  linarith [Real.exp_lt_one_iff.mpr h]

theorem fraction_spec {t a₀ a : ℝ} (ht : 1<t) (ha : 0<a₀) (h : a₀≤a) :
    2*fraction t a₀*Real.exp ((t-1)*a)+Real.exp ((t-1)*(a/2)) ≤ Real.exp ((t-1)*a) := by
  have he : Real.exp ((t-1)*(a/2)) =
      Real.exp (-((t-1)*a/2))*Real.exp ((t-1)*a) := by rw [←Real.exp_add]; congr 1; ring
  have mono : Real.exp (-((t-1)*a/2)) ≤ Real.exp (-((t-1)*a₀/2)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.le)])
  have sub : Real.exp (-((t-1)*a₀/2))≤1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) ha.le]
  have frac : 2*fraction t a₀+Real.exp (-((t-1)*a/2))≤1 := by unfold fraction; linarith
  rw [he,←add_mul]
  simpa using mul_le_mul_of_nonneg_right frac (Real.exp_pos ((t-1)*a)).le

/-- The true bin at each order, retaining its mark contrast and original hit mass. -/
theorem split_law (p : Law X) {W t a₀ u K : ℝ} (hw : 0<W) (ht : 1<t) (ha : 0<a₀)
    (strong : a₀≤energy W t p.val) (cap : ∀ x,W*p.val x≤Real.exp K) :
    let a := energy W t p.val
    let θ := fraction t a₀
    (∃ H : Finset X, H.Nonempty ∧ (∀ x∈H,Real.exp (a/2)≤W*p.val x) ∧
      θ*Real.exp ((t-1)*(a-u)) ≤ ∑ x∈H,p.val x) ∨
    ∃ (j : ℕ) (T : Finset X), T.Nonempty ∧ u-1<(j:ℝ) ∧ (j:ℝ)≤K ∧
      (∀ x∈T, Real.exp (j:ℝ)≤W*p.val x ∧ W*p.val x≤Real.exp ((j:ℝ)+1)) ∧
      (j:ℝ)≤Real.log (W/T.card) ∧
      Real.log (W/T.card)≤t*((j:ℝ)+1)-(t-1)*a+2*Real.log (1+(j:ℝ))-Real.log (θ/2) := by
  have h := LocalMomentLevels.split (u:=u) (fun x => W*p.val x) hw ht (ha.trans_le strong)
    (fraction_pos ht ha) (fraction_spec ht ha strong) (fun x=>mul_nonneg hw.le (p.nonneg x))
    (by rw [←mul_sum,p.total,mul_one]) cap (moment_identity p hw ht).ge
  rcases h with ⟨H,hl,hs,hm⟩|hh
  · left
    refine ⟨H,hl,hs,?_⟩
    rw [←mul_sum,mul_assoc] at hm
    exact (mul_le_mul_iff_right₀ hw).mp hm
  · exact Or.inr hh

end R3.MomentStateLevels
