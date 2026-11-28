import R3.KernelAverage
import R3.SeedSpectrum

/-! # Fourier multiplier of the actual additive posterior shift law -/

open Finset Complex Matrix
open scoped BigOperators Pointwise
namespace R3.FourierKernel

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Fourier coefficient of the displacement probability; the symmetry of the
law makes the sign convention irrelevant. -/
noncomputable def symbol (S B : Finset G) (m : ℕ) (χ : AddChar G Circle) : ℂ :=
  ∑ d, (ShiftLaw.law S B m d : ℂ) * (χ d : ℂ)

omit [Fintype G] [DecidableEq G] in
private theorem char_gram {A : Type*} (T : Finset A) (e : A → G) (χ : AddChar G Circle) :
    (∑ s ∈ T, ∑ y ∈ T, (χ (e s - e y) : ℂ)) =
      (↑(‖∑ s ∈ T, (χ (e s) : ℂ)‖^2) : ℂ) := by
  classical
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro y _
  rw [χ.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- The additive-chain multiplier equals the observation-weighted square of
the Fourier mean of the compatible anchors. -/
theorem symbol_eq_seedSymbol (S B : Finset G) (m : ℕ) (χ : AddChar G Circle) :
    symbol S B m χ = (SeedSpectrum.seedSymbol S B m (fun d => (χ d : ℂ)) : ℂ) := by
  classical
  have hr (T : Finset ↥S) :
      (∑ s ∈ T, ∑ y ∈ T, ((χ ((s:G)-y)) : ℂ).re) / T.card =
      (T.card : ℝ) * ‖(∑ s ∈ T, (χ (s:G):ℂ)) / (T.card : ℂ)‖^2 := by
    have hg := congrArg Complex.re (char_gram T (fun s => (s:G)) χ)
    simp only [Complex.re_sum, Complex.ofReal_re] at hg
    rw [hg, norm_div, Complex.norm_natCast, div_pow]
    by_cases ht : T.card = 0
    · simp [ht]
    · have htr : (T.card : ℝ) ≠ 0 := by exact_mod_cast ht
      field_simp
  have him (T : Finset ↥S) : (∑ s ∈ T, ∑ y ∈ T, ((χ ((s:G)-y)) : ℂ).im) = 0 := by
    have hg := congrArg Complex.im (char_gram T (fun s => (s:G)) χ)
    simpa only [Complex.im_sum, Complex.ofReal_im] using hg
  apply Complex.ext
  · simp only [symbol, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, SeedSpectrum.seedSymbol]
    rw [KernelAverage.law_mixture S B m (fun d => (χ d : ℂ).re)]
    simp_rw [hr]
  · simp only [symbol, Complex.im_sum, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, add_zero]
    rw [KernelAverage.law_mixture S B m (fun d => (χ d : ℂ).im)]
    simp [him]

end R3.FourierKernel
