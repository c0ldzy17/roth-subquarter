import R3.RelativeSpectrum
import Mathlib.Analysis.Complex.Basic

/-! Relative Riesz-product dimension bound in terms of the expected squared
modulus of finite conditional Fourier coefficients. -/

open scoped BigOperators
namespace R3.CharacterBudget

noncomputable def mean {X : Type*} [Fintype X] (p : X → ℝ) (φ : X → ℂ) : ℂ :=
  ∑ x, (p x : ℂ) * φ x

private noncomputable def align (a : ℂ) : ℂ := (starRingEnd ℂ) a / (‖a‖ : ℂ)

private theorem norm_align (a : ℂ) : ‖align a‖ ≤ 1 := by
  by_cases h : a = 0
  · simp [align, h]
  · simp [align, norm_ne_zero_iff.mpr h]

private theorem align_mul (a : ℂ) : align a * a = (‖a‖ : ℂ) := by
  by_cases h : a = 0
  · simp [align, h]
  · have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [align, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
    push_cast
    field_simp

private theorem norm_mean_le {X : Type*} [Fintype X] (p : X → ℝ) (φ : X → ℂ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖mean p φ‖ ≤ 1 := calc
  _ ≤ ∑ x, ‖(p x : ℂ) * φ x‖ := norm_sum_le ..
  _ ≤ ∑ x, p x := Finset.sum_le_sum fun x _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp x)]
    simpa using mul_le_mul_of_nonneg_left (hφ x) (hp x)
  _ = _ := hp1

/-- Every relative-dissociated family detected above η costs η per coordinate
in average posterior relative entropy, up to the absolute factor eight.
The Riesz-product hypothesis is imposed directly on the reference measure. -/
theorem relative_dimension {X Γ Z : Type*} [Fintype X] [Fintype Γ] [Fintype Z]
    (w : Z → ℝ) (p : Z → X → ℝ) (q : X → ℝ) (φ : Γ → X → ℂ)
    (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    (hp : ∀ z x, 0 ≤ p z x) (hq : ∀ x, 0 ≤ q x)
    (hac : ∀ z x, 0 < p z x → 0 < q x) (hp1 : ∀ z, ∑ x, p z x = 1)
    (hφ : ∀ j x, ‖φ j x‖ ≤ 1) {M I η : ℝ} (hM : 0 < M)
    (riesz : ∀ c : Γ → ℂ, (∀ j, ‖c j‖ ≤ 1) →
      ∑ x, q x * (∏ j, (1 + (c j * φ j x).re)) ≤ M)
    (info : ∑ z, w z * (∑ x, p z x * Real.log (p z x/q x)) ≤ I)
    (detected : ∀ j, η ≤ ∑ z, w z * ‖mean (p z) (φ j)‖^2) :
    (Fintype.card Γ : ℝ) * η ≤ 8 * (I + Real.log M) := by
  classical
  let a (z : Z) (j : Γ) := mean (p z) (φ j)
  let v (z : Z) (j : Γ) (x : X) := (align (a z j) * φ j x).re
  have hv (z : Z) (j : Γ) (x : X) : |v z j x| ≤ 1 := calc
    _ ≤ ‖align (a z j) * φ j x‖ := Complex.abs_re_le_norm _
    _ = _ := norm_mul ..
    _ ≤ 1 := by simpa using mul_le_mul (norm_align _) (hφ j x) (norm_nonneg _) zero_le_one
  have hm (z : Z) (j : Γ) : ‖a z j‖ = ∑ x, p z x * v z j x := by
    have id (x : X) : (align (a z j) * ((p z x : ℂ) * φ j x)).re = p z x * v z j x := by
      rw [mul_left_comm]
      simp [v, Complex.mul_re]
    have h := congrArg Complex.re (align_mul (a z j))
    change (align (a z j) * (∑ x, (p z x : ℂ) * φ j x)).re = _ at h
    simpa only [Finset.mul_sum, Complex.re_sum, id, Complex.ofReal_re] using h.symm
  apply R3.RelativeSpectrum.posterior_dimension w p q v (fun z j => ‖a z j‖) hw hw1 hp hq hac hp1 hv hm hM _ info detected
  intro z
  let c (j : Γ) : ℂ := ((‖a z j‖ / 4 : ℝ) : ℂ) * align (a z j)
  have hc (j : Γ) : ‖c j‖ ≤ 1 := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have n := norm_mean_le (p z) (φ j) (hp z) (hp1 z) (hφ j)
    change ‖a z j‖ ≤ 1 at n
    calc
      _ ≤ (‖a z j‖ / 4) * 1 := mul_le_mul_of_nonneg_left (norm_align _) (by positivity)
      _ ≤ _ := by linarith
  have id (x : X) (j : Γ) : (c j * φ j x).re = ‖a z j‖ * v z j x / 4 := by
    dsimp only [c]
    rw [mul_assoc, Complex.mul_re]
    simp [v]
    ring
  simpa only [id] using riesz c hc

end R3.CharacterBudget
