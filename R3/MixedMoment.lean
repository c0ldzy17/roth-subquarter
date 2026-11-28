import R3.Sifting
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite moments and conjugate-order convolution energies for the tangent sift. -/

open scoped BigOperators
namespace R3.MixedMoment
variable {I : Type*} [Fintype I]

/-- An unnormalized moment. The weight may encode the joint law of window endpoints. -/
def moment (w F : I → ℝ) (p : ℕ) : ℝ := ∑ i, w i * F i ^ p

theorem moment_logconvex (w F : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ i, 0 ≤ F i) (p : ℕ) :
    moment w F (p+1)^2 ≤ moment w F p * moment w F (p+2) := by
  have h := R3.Sifting.weighted_square Finset.univ (fun i => w i * F i ^ p) F
    (fun i => mul_nonneg (hw i) (pow_nonneg (hF i) p))
  simpa only [moment, pow_add, pow_one, mul_assoc] using h

theorem moment_cap (w F : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ i, 0 ≤ F i) {B : ℝ} (hB : ∀ i, F i ≤ B) (p : ℕ) :
    moment w F (p+1) ≤ moment w F p * B := by
  unfold moment
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB i) (mul_nonneg (hw i) (pow_nonneg (hF i) _))

/-- A single positive atom suffices for every logarithm in the moment argument. -/
theorem moment_pos (w F : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hF : ∀ i, 0 ≤ F i)
    (h : ∃ i, 0 < w i ∧ 0 < F i) (p : ℕ) : 0 < moment w F p := by
  obtain ⟨i,hi,hfi⟩ := h
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (pow_nonneg (hF j) _))
    ⟨i, Finset.mem_univ _, mul_pos hi (pow_pos hfi _)⟩

noncomputable def slope (w F : I → ℝ) (p : ℕ) : ℝ :=
  Real.log (moment w F (p+1)) - Real.log (moment w F p)

theorem slope_mono (w F : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hF : ∀ i, 0 ≤ F i)
    (h : ∃ i, 0 < w i ∧ 0 < F i) : Monotone (slope w F) := by
  apply monotone_nat_of_le_succ
  intro p
  have pos := moment_pos w F hw hF h
  have hlog := Real.log_le_log (sq_pos_of_pos (pos (p+1))) (moment_logconvex w F hw hF p)
  rw [Real.log_pow, Real.log_mul (pos p).ne' (pos (p+2)).ne'] at hlog
  unfold slope
  push_cast at hlog
  linarith

theorem slope_upper (w F : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hF : ∀ i, 0 ≤ F i)
    (h : ∃ i, 0 < w i ∧ 0 < F i) {B : ℝ} (hB : ∀ i, F i ≤ B) (p : ℕ) :
    slope w F p ≤ Real.log B := by
  have pos := moment_pos w F hw hF h
  obtain ⟨i,_,hp⟩ := h
  have hlog := Real.log_le_log (pos (p+1)) (moment_cap w F hw hF hB p)
  rw [Real.log_mul (pos p).ne' (hp.trans_le (hB i)).ne'] at hlog
  exact sub_le_iff_le_add.mpr (by linarith)

/-- The tangent slope dominates the secant from zero for a probability weight. -/
theorem secant_le_slope (w F : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hF : ∀ i, 0 ≤ F i)
    (h : ∃ i, 0 < w i ∧ 0 < F i) (mass : ∑ i, w i = 1) (p : ℕ) :
    Real.log (moment w F p) ≤ (p:ℝ) * slope w F p := by
  induction p with
  | zero => simp [moment, mass]
  | succ p ih =>
    have hs := slope_mono w F hw hF h (Nat.le_succ p)
    have hmul := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p (α := ℝ))
    have hid : Real.log (moment w F (p+1)) = Real.log (moment w F p) + slope w F p := by
      unfold slope
      ring
    rw [Nat.cast_succ, hid]
    linarith

/-- The logarithmic local Rényi energy relative to a window of cardinality W. -/
noncomputable def energy (W p : ℝ) (f : I → ℝ) : ℝ :=
  Real.log ((∑ i, (f i)^p) * W^(p-1)) / (p-1)

theorem energy_expand {W p : ℝ} {f : I → ℝ} (hW : 0 < W) (hp : 1 < p)
    (hs : 0 < ∑ i, (f i)^p) :
    (p-1)*energy W p f = Real.log (∑ i, (f i)^p) + (p-1)*Real.log W := by
  unfold energy
  field_simp [sub_ne_zero.mpr hp.ne']
  rw [Real.log_mul hs.ne' (Real.rpow_pos_of_pos hW _).ne', Real.log_rpow hW]

/-- Hölder in precisely the normalization of the two mixed tangent inequalities. -/
theorem log_inner_le_energies (f g : I → ℝ) {W p q : ℝ} (hW : 0 < W)
    (hpq : p.HolderConjugate q) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (inner : 0 < ∑ i, f i * g i) :
    p * Real.log (W * ∑ i, f i * g i) ≤ (p-1)*energy W p f + energy W q g := by
  have hp := hpq.lt
  have hq := hpq.symm.lt
  have hpp := hpq.pos
  have hqq := hpq.symm.pos
  have hold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun i _ => hf i) (fun i _ => hg i)
  have hs : 0 < ∑ i, (f i)^p := by
    by_contra! hh
    have hz : ∑ i, (f i)^p = 0 := le_antisymm hh
      (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hf i) _))
    rw [hz, Real.zero_rpow (by positivity : 1 / p ≠ 0), zero_mul] at hold
    linarith
  have ht : 0 < ∑ i, (g i)^q := by
    by_contra! hh
    have hz : ∑ i, (g i)^q = 0 := le_antisymm hh
      (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hg i) _))
    rw [hz, Real.zero_rpow (by positivity : 1 / q ≠ 0), mul_zero] at hold
    linarith
  have hlog := Real.log_le_log inner hold
  rw [Real.log_mul (Real.rpow_pos_of_pos hs _).ne' (Real.rpow_pos_of_pos ht _).ne',
    Real.log_rpow hs, Real.log_rpow ht] at hlog
  have hrel := hpq.mul_eq_add
  have hmul := mul_le_mul_of_nonneg_left hlog hpp.le
  have e1 := energy_expand (f := f) hW hp hs
  have e2 := energy_expand (f := g) hW hq ht
  rw [Real.log_mul hW.ne' inner.ne', e1]
  apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hq)).mp
  rw [add_mul, mul_comm (energy W q g), e2]
  have h1 : p*(1/p) = 1 := by field_simp
  have h2 : p*(1/q)*(q-1) = 1 := by field_simp; nlinarith
  have h3 : p*(q-1) = (p-1)*(q-1) + (q-1) := by ring
  have hbase := mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr hq.le)
  linear_combination hbase +
    ((q-1)*Real.log (∑ i, (f i)^p)) * h1 +
    (Real.log (∑ i, (g i)^q)) * h2

end R3.MixedMoment
