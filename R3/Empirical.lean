import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-! # The exponential moment of a bounded empirical mean -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace R3.Empirical

variable {H : Type*} [Fintype H] [Nonempty H]

noncomputable def mean (f : H → ℝ) : ℝ := (∑ h, f h) / Fintype.card H

private theorem uniform_integral [MeasurableSpace H] [MeasurableSingletonClass H] (f : H → ℝ) :
    ∫ h, f h ∂(PMF.uniformOfFintype H).toMeasure = mean f := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum, mean, div_eq_inv_mul]

/-- Hoeffding's exponential moment for a uniform finite sample, with length
one support interval and the sharp variance proxy 1/4. -/
theorem one_sample (f : H → ℝ) (hf : ∀ h, f h ∈ Set.Icc 0 1) (t : ℝ) :
    mean (fun h => Real.exp (t*(f h-mean f))) ≤ Real.exp (t^2/8) := by
  let : MeasurableSpace H := ⊤
  let μ := (PMF.uniformOfFintype H).toMeasure
  have hm : AEMeasurable f μ := (measurable_of_countable f).aemeasurable
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) hm
    (Filter.Eventually.of_forall hf)).mgf_le t
  simp only [mgf, μ, uniform_integral] at h
  convert h using 2
  norm_num
  ring

/-- Mean of m independent samples. -/
noncomputable def empirical {m : ℕ} (f : H → ℝ) (x : Fin m → H) : ℝ :=
  (∑ k, f (x k)) / m

theorem empirical_mgf (m : ℕ) (hm : 0 < m) (f : H → ℝ)
    (hf : ∀ h, f h ∈ Set.Icc 0 1) (t : ℝ) :
    mean (fun x : Fin m → H => Real.exp (t*(empirical f x - mean f))) ≤
      Real.exp (t^2/(8*m)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have fac (x : Fin m → H) :
      Real.exp (t*(empirical f x - mean f)) = ∏ i, Real.exp ((t/m)*(f (x i)-mean f)) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [empirical, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmean : mean (fun x : Fin m → H => Real.exp (t*(empirical f x-mean f))) =
      (mean (fun h => Real.exp ((t/m)*(f h-mean f))))^m := by
    change (∑ x : Fin m → H, Real.exp (t*(empirical f x - mean f))) /
      Fintype.card (Fin m → H) = ((∑ h, Real.exp ((t/m)*(f h-mean f))) / Fintype.card H)^m
    simp only [fac, div_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [Fintype.sum_pow (fun h => Real.exp ((t/m)*(f h-mean f))) m]
  rw [hmean]
  calc
    _ ≤ (Real.exp ((t/m)^2/8))^m := by
      apply pow_le_pow_left₀ _ (one_sample f hf (t/m))
      exact div_nonneg (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

end R3.Empirical
