import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A finite entropy estimate for Riesz products. Functions on the underlying
finite space are point masses. The reference law may vanish off its support. -/

open scoped BigOperators
namespace R3.RelativeSpectrum

/-- Relative entropy controls a positive test by its reference expectation. -/
theorem log_test {X : Type*} [Fintype X] (p q f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hac : ∀ x, 0 < p x → 0 < q x) (hf : ∀ x, 0 < f x)
    (hprob : ∑ x, p x = 1) {M : ℝ} (hM : 0 < M) (hcap : ∑ x, q x * f x ≤ M) :
    (∑ x, p x * Real.log (f x)) ≤
      (∑ x, p x * Real.log (p x / q x)) + Real.log M := by
  have hx (x : X) : p x * Real.log (f x) ≤
      p x * Real.log (p x/q x) + p x * Real.log M + q x * f x / M - p x := by
    by_cases h : p x = 0
    · simp [h, div_nonneg (mul_nonneg (hq x) (hf x).le) hM.le]
    have px : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm h)
    have qx := hac x px
    have R := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos qx (hf x)) (mul_pos px hM))
    rw [Real.log_div (mul_ne_zero qx.ne' (hf x).ne') (mul_ne_zero px.ne' hM.ne'),
      Real.log_mul qx.ne' (hf x).ne', Real.log_mul px.ne' hM.ne'] at R
    rw [Real.log_div px.ne' qx.ne']
    have hcancel : p x * (q x * f x / (p x * M)) = q x * f x / M := by
      field_simp
    have I := mul_le_mul_of_nonneg_left R px.le
    simp only [mul_sub, mul_add, hcancel, mul_one] at I
    nlinarith only [I]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset X)) => hx x
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, hprob, one_mul] at hsum
  have divcap : (∑ x, q x * f x) / M ≤ 1 := (div_le_one hM).2 hcap
  linarith

private theorem log_one_add_lower (x : ℝ) (hx : -(1/2 : ℝ) ≤ x) :
    x - 2*x^2 ≤ Real.log (1+x) := by
  have hx' : 0 < 1+x := by linarith
  have L := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
  rw [Real.log_inv] at L
  have haux : x - 2*x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [le_sub_iff_add_le, ← one_div, ← le_sub_iff_add_le']
    apply (div_le_iff₀ hx').2
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 2*x+1)]
  linarith

/-- If the Riesz product of bounded coordinate functions has small reference
expectation, the sum of squared coordinate biases costs relative entropy.
The functions may be real projections of characters with their phases chosen
to align the complex means. -/
theorem squared_bias_budget {X Γ : Type*} [Fintype X] [Fintype Γ]
    (p q : X → ℝ) (v : Γ → X → ℝ) (m : Γ → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hac : ∀ x, 0 < p x → 0 < q x)
    (hprob : ∑ x, p x = 1) (hv : ∀ j x, |v j x| ≤ 1)
    (hm : ∀ j, m j = ∑ x, p x * v j x) {M : ℝ} (hM : 0 < M)
    (test : ∑ x, q x * (∏ j, (1 + m j * v j x / 4)) ≤ M) :
    (∑ j, (m j)^2) / 8 ≤ (∑ x, p x * Real.log (p x/q x)) + Real.log M := by
  classical
  have bounded (j : Γ) : |m j| ≤ 1 := calc
    _ = |∑ x, p x * v j x| := by rw [hm]
    _ ≤ ∑ x, |p x * v j x| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x, p x := Finset.sum_le_sum fun x _ => by
      rw [abs_mul, abs_of_nonneg (hp x)]
      simpa using mul_le_mul_of_nonneg_left (hv j x) (hp x)
    _ = _ := hprob
  have prod_bound (j : Γ) (x : X) : |m j * v j x| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (bounded j) (hv j x) (abs_nonneg _) zero_le_one
  have positive (j : Γ) (x : X) : 0 < 1 + m j * v j x / 4 := by
    have h := (abs_le.mp (prod_bound j x)).1
    linarith
  have each (j : Γ) (x : X) :
      m j * v j x / 4 - (m j)^2/8 ≤ Real.log (1 + m j * v j x / 4) := by
    have h := (abs_le.mp (prod_bound j x)).1
    have L := log_one_add_lower (m j * v j x / 4) (by linarith)
    have v2 : (v j x)^2 ≤ 1 := by
      have hh := abs_le.mp (hv j x)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith [hh.1] : 0 ≤ 1+v j x)]
    nlinarith [mul_nonneg (sq_nonneg (m j)) (sub_nonneg.mpr v2)]
  have summed (j : Γ) :
      (m j)^2/8 ≤ ∑ x, p x * Real.log (1 + m j * v j x / 4) := by
    have H := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset X)) =>
      mul_le_mul_of_nonneg_left (each j x) (hp x)
    have id (x : X) : p x * (m j * v j x / 4 - (m j)^2/8) =
      (p x * v j x) * (m j/4) - p x * ((m j)^2/8) := by ring
    simp only [id, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hm j, hprob, one_mul] at H
    nlinarith
  have T := log_test p q (fun x => ∏ j, (1 + m j * v j x / 4)) hp hq hac
    (fun x => Finset.prod_pos fun j _ => positive j x) hprob hM test
  have S := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset Γ)) => summed j
  rw [← Finset.sum_div, Finset.sum_comm] at S
  have E (x : X) : p x * Real.log (∏ j, (1 + m j * v j x / 4)) =
      ∑ j, p x * Real.log (1 + m j * v j x / 4) := by
    rw [Real.log_prod (fun j _ => (positive j x).ne'), Finset.mul_sum]
  simp_rw [E] at T
  exact S.trans T

/-- Averaging the entropy inequality bounds the size of a family of coordinates
that remain biased after observing the data. The test cap is the relative
Riesz-product hypothesis, and the squared bias is a posterior second moment. -/
theorem posterior_dimension {X Γ Z : Type*} [Fintype X] [Fintype Γ] [Fintype Z]
    (w : Z → ℝ) (p : Z → X → ℝ) (q : X → ℝ) (v : Z → Γ → X → ℝ)
    (m : Z → Γ → ℝ) (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    (hp : ∀ z x, 0 ≤ p z x) (hq : ∀ x, 0 ≤ q x)
    (hac : ∀ z x, 0 < p z x → 0 < q x) (hprob : ∀ z, ∑ x, p z x = 1)
    (hv : ∀ z j x, |v z j x| ≤ 1)
    (hm : ∀ z j, m z j = ∑ x, p z x * v z j x)
    {M I η : ℝ} (hM : 0 < M)
    (test : ∀ z, ∑ x, q x * (∏ j, (1 + m z j * v z j x / 4)) ≤ M)
    (info : ∑ z, w z * (∑ x, p z x * Real.log (p z x/q x)) ≤ I)
    (detected : ∀ j, η ≤ ∑ z, w z * (m z j)^2) :
    (Fintype.card Γ : ℝ) * η ≤ 8 * (I + Real.log M) := by
  classical
  have one_row (z : Z) : w z * (∑ j, (m z j)^2) ≤
      8*(w z * (∑ x, p z x * Real.log (p z x/q x)) + w z * Real.log M) := by
    have h := squared_bias_budget (p z) q (v z) (m z) (hp z) hq (hac z)
      (hprob z) (hv z) (hm z) hM (test z)
    have hw' := mul_le_mul_of_nonneg_left h (hw z)
    linarith only [hw']
  have low := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset Γ)) => detected j
  have high := Finset.sum_le_sum fun z (_ : z ∈ (Finset.univ : Finset Z)) => one_row z
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [Finset.sum_comm] at low
  simp_rw [← Finset.mul_sum] at low
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    hw1, one_mul] at high
  linarith

end R3.RelativeSpectrum
