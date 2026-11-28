import R3.RootPath
import R3.FourierKernel

/-!
# A complete unweighted posterior smoothing theorem

The displacement law depends only on the two finite sampling sets and the
sample count. The two averaging inequalities, positivity, support, symmetry,
and relative spectral-dimension estimate use that same law.
-/

open Finset Matrix
open scoped BigOperators Pointwise
namespace R3.Posterior

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- Averaging on a finite window. -/
noncomputable def average (M : Finset G) (f : G → ℝ) : ℝ := (∑ i ∈ M, f i) / M.card

/-- k applications of the additive posterior shift law. -/
noncomputable def smooth (S B : Finset G) (m k : ℕ) (f : G → ℝ) (i : G) : ℝ :=
  ∑ j, ((AdditivePath.kernel S B m)^k) i j * f j

/-- Both forms of the posterior averaging inequality, with explicit constants
and the genuine k-fold Minkowski enlargement. -/
theorem averaging (S B M : Finset G) (hS : S.Nonempty) (hB : B.Nonempty) (hM : M.Nonempty)
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (v : G → ℝ) (hv : ∀ x, v x ∈ Set.Icc 0 1) :
    let f := AdditivePath.signal B v
    let e := Real.log (((M+k • (S-S)).card:ℝ)/M.card)
    |average M (smooth S B m k f) - average M f| ≤ Real.sqrt (((k:ℝ)/m)*e) ∧
    |Real.sqrt (average M (smooth S B m k f)) - Real.sqrt (average M f)| ≤
      Real.sqrt ((108+64*Real.exp (1/2))*(k:ℝ)/m*(1+e)) := by
  dsimp only
  constructor
  · have h := Endpoint.additive_posterior_drift S B M hS hB hM m k hm hk v hv
    let P := (AdditivePath.kernel S B m)^k
    let f := AdditivePath.signal B v
    have row (i : G) : ∑ j, (f j-f i)*P i j = smooth S B m k f i - f i := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ j, P i j = 1 from AdditivePath.kernel_power_rows S B hS hB m k i, mul_one]
      congr 1
      apply sum_congr rfl
      intro j _
      exact mul_comm _ _
    change |(∑ i ∈ M, ∑ j, (f j-f i)*P i j) / M.card| ≤ _ at h
    simp only [row, Finset.sum_sub_distrib, sub_div] at h
    exact h
  · exact RootPath.additive_sqrt_walk S B M hS hB hM m k hm hk v hv

/-- The Fourier symbol is real and lies between zero and one. -/
theorem multiplier_range (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (m : ℕ) (χ : AddChar G Circle) :
    (FourierKernel.symbol S B m χ).im = 0 ∧
    (FourierKernel.symbol S B m χ).re ∈ Set.Icc 0 1 := by
  have hs := FourierKernel.symbol_eq_seedSymbol S B m χ
  constructor
  · rw [hs, Complex.ofReal_im]
  constructor
  · rw [hs, Complex.ofReal_re]
    unfold SeedSpectrum.seedSymbol
    positivity
  · simp only [FourierKernel.symbol, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    calc
      _ ≤ ∑ d, ShiftLaw.law S B m d * 1 := sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left
        ((Complex.re_le_norm _).trans_eq (Circle.norm_coe (χ d)))
        (ShiftLaw.law_nonnegative S B m d))
      _ = _ := by simp only [mul_one, ShiftLaw.law_mass S B hS hB m]

/-- Relative spectral dimension for the actual shift law at actual characters.
The reference Riesz product has an arbitrary positive expectation cap. -/
theorem spectral_dimension {Γ : Type*} [Fintype Γ] (S B : Finset G) (m : ℕ)
    (hS : S.Nonempty) (hB : B.Nonempty) (χ : Γ → AddChar G Circle) {C η : ℝ} (hC : 0 < C)
    (hrel : ∀ c : Γ → ℂ, (∀ j, ‖c j‖ ≤ 1) →
      (∑ x : ↥S, (S.card:ℝ)⁻¹ * ∏ j, (1 + (c j * (χ j (x:G):ℂ)).re)) ≤ C)
    (hspec : ∀ j, η ≤ (FourierKernel.symbol S B m (χ j)).re) :
    (Fintype.card Γ:ℝ) * η ≤ 8 * ((m:ℝ)*Real.log (((B-S).card:ℝ)/B.card)+Real.log C) := by
  apply SeedSpectrum.additive_relative_dimension S B m hS hB (fun j x => (χ j x : ℂ))
    (fun j x => (Circle.norm_coe _).le) hC hrel
  intro j
  simpa [FourierKernel.symbol_eq_seedSymbol] using hspec j

end R3.Posterior
