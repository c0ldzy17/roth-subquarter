import R3.AdditivePath
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # From endpoint exponential moments to a sharp additive posterior bound -/

open Finset Matrix
open scoped BigOperators Pointwise
namespace R3.Endpoint

/-- Optimize a two-sided Gaussian exponential-moment estimate for finite
nonnegative weights. The logarithmic cost comes exclusively from endpoint
enlargement. -/
theorem mgf_to_mean {I : Type*} (D : Finset I) (w f : I → ℝ) {M U k m : ℝ}
    (hM : 0 < M) (hU : 0 < U) (hk : 0 < k) (hm : 0 < m)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hsum : ∑ i ∈ D, w i = M)
    (hmgf : ∀ t : ℝ, (∑ i ∈ D, Real.exp (t*f i) * w i) ≤
      Real.sqrt M * Real.sqrt U * Real.exp (k*t^2/(2*m))) :
    |(∑ i ∈ D, f i*w i)/M| ≤ Real.sqrt ((k/m)*Real.log (U/M)) := by
  let x := (∑ i ∈ D, f i*w i)/M
  have hwt : 0 < ∑ i ∈ D, w i := hsum ▸ hM
  have hlin (t : ℝ) : t*x ≤ Real.log (U/M)/2 + k*t^2/(2*m) := by
    have hJ := convexOn_exp.map_centerMass_le (t := D) (w := w) (p := fun i => t*f i)
      hw hwt (fun _ _ => Set.mem_univ _)
    simp only [Finset.centerMass, hsum, smul_eq_mul, Function.comp_apply] at hJ
    have hX : M⁻¹ * (∑ i ∈ D, w i * (t*f i)) = t*x := by
      change _ = t * ((∑ i ∈ D, f i*w i) / M)
      have hsm : (∑ i ∈ D, w i * (t*f i)) = t * ∑ i ∈ D, f i * w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsm]
      ring
    have ht : Real.exp (t*x) * M ≤ ∑ i ∈ D, Real.exp (t*f i)*w i := by
      rw [hX] at hJ
      apply (le_div_iff₀ hM).mp
      simpa only [div_eq_inv_mul, mul_comm (w _) (Real.exp _)] using hJ
    have hc := ht.trans (hmgf t)
    have hd : 0 < Real.sqrt M * Real.sqrt U := mul_pos (Real.sqrt_pos.2 hM) (Real.sqrt_pos.2 hU)
    have he := (Real.le_log_iff_exp_le (div_pos (mul_pos hd (Real.exp_pos _)) hM)).2
      ((le_div_iff₀ hM).2 hc)
    rw [Real.log_div (mul_pos hd (Real.exp_pos _)).ne' hM.ne',
      Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (Real.sqrt_pos.2 hM).ne' (Real.sqrt_pos.2 hU).ne',
      Real.log_sqrt hM.le, Real.log_sqrt hU.le] at he
    rw [Real.log_div hU.ne' hM.ne']
    linarith
  have opt := hlin (m*x/k)
  have he : m*x/k*x - k*(m*x/k)^2/(2*m) = m*x^2/(2*k) := by
    field_simp
    ring
  have hd : m*x^2/(2*k) ≤ Real.log (U/M)/2 := by rw [← he]; linarith
  have hopt := (div_le_iff₀ (by positivity : 0 < 2*k)).mp hd
  change |x| ≤ _
  apply Real.abs_le_sqrt
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

section Additive

open R3.AdditivePath

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Expected drift of the actual additive posterior transition, starting at
uniform points of M. The square of this drift costs only k/m times the log
growth of M. All sets and probability normalizations are explicit. -/
theorem additive_posterior_drift (S B M : Finset G)
    (hS : S.Nonempty) (hB : B.Nonempty) (hM : M.Nonempty) (m k : ℕ)
    (hm : 0 < m) (hk : 0 < k) (v : G → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1) :
    |(∑ i ∈ M, ∑ j, (signal B v j - signal B v i) * ((kernel S B m)^k) i j) / M.card| ≤
      Real.sqrt (((k : ℝ)/m) * Real.log (((M + k • (S-S)).card : ℝ) / M.card)) := by
  classical
  let U := reach S M k
  let P := (kernel S B m)^k
  have hz (i : G) (hi : i ∈ M) (j : G) (hj : j ∉ U) : P i j = 0 := by
    by_contra hne
    exact hj (kernel_power_support S B M m k i hi j hne)
  have hrestrict (i : G) (hi : i ∈ M) (f : G → ℝ) :
      (∑ j ∈ U, f j * P i j) = ∑ j, f j * P i j :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [hz i hi j hj])
  have hrow (i : G) (hi : i ∈ M) : ∑ j ∈ U, P i j = 1 := by
    have h := hrestrict i hi (fun _ => 1)
    simpa only [one_mul, P, kernel_power_rows S B hS hB] using h
  have hU : U.Nonempty := by
    obtain ⟨i,hi⟩ := hM
    by_contra! he
    have h := hrow i hi
    simp [he] at h
  have hmass : ∑ ij ∈ M ×ˢ U, P ij.1 ij.2 = (M.card : ℝ) := by
    rw [Finset.sum_product]
    calc
      _ = ∑ _i ∈ M, (1 : ℝ) := by
        apply sum_congr rfl
        intro i hi
        exact hrow i hi
      _ = _ := by simp
  have h := mgf_to_mean (M ×ˢ U) (fun ij => P ij.1 ij.2)
    (fun ij => signal B v ij.2-signal B v ij.1)
    (by exact_mod_cast hM.card_pos) (by exact_mod_cast hU.card_pos)
    (by exact_mod_cast hk) (by exact_mod_cast hm)
    (fun ij _ => Reversible.pow_nonnegative _ (kernel_nonnegative S B m) k ij.1 ij.2)
    hmass (fun t => additive_mgf S B hS hB m hm v hv t k M U)
  rw [Finset.sum_product] at h
  have hsum :
      (∑ i ∈ M, ∑ j ∈ U, (signal B v j-signal B v i) * P i j) =
      ∑ i ∈ M, ∑ j, (signal B v j-signal B v i) * P i j := by
    apply sum_congr rfl
    intro i hi
    exact hrestrict i hi _
  rw [hsum] at h
  simpa only [P, U, reach_formula] using h

end Additive

end R3.Endpoint
