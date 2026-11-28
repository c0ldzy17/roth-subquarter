import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The extremal function and the last scalar implication

This file uses mathlib's actual Roth number. Its last theorem takes the terminal
arithmetic estimate as an explicit hypothesis. Establishing that estimate is
the additive-combinatorial part of the quarter-power manuscript.
-/

open Filter Asymptotics
namespace R3

/-- The extremal problem on the one-based interval of the question. -/
theorem oneBased_interval (n : ℕ) :
    addRothNumber (Finset.Ico 1 (n+1)) = rothNumberNat n := by
  simpa using addRothNumber_Ico 1 (n+1)

/-- The density tends to zero, by mathlib's formalization of Roth's theorem. -/
theorem qualitative_Roth :
    Tendsto (fun n : ℕ => (rothNumberNat n : ℝ) / n) atTop (nhds 0) :=
  rothNumberNat_isLittleO_id.tendsto_div_nhds_zero

/-- Mathlib's quantitative form of Behrend's construction. -/
theorem behrend_lower (n : ℕ) :
    (n : ℝ) * Real.exp (-4 * Real.sqrt (Real.log n)) ≤ rothNumberNat n :=
  Behrend.roth_lower_bound

/-- Log reciprocal density of a largest integer progression-free set. -/
noncomputable def deficit (n : ℕ) : ℝ := Real.log ((n : ℝ) / rothNumberNat n)

theorem roth_pos {n : ℕ} (hn : 0 < n) : 0 < (rothNumberNat n : ℝ) := by
  exact (mul_pos (by exact_mod_cast hn) (Real.exp_pos _)).trans_le (behrend_lower n)

theorem deficit_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ deficit n := by
  apply Real.log_nonneg
  exact (one_le_div (roth_pos hn)).2 (by exact_mod_cast rothNumberNat_le n)

theorem roth_eq_exp_neg_deficit {n : ℕ} (hn : 0 < n) :
    (rothNumberNat n : ℝ) = n * Real.exp (-deficit n) := by
  rw [deficit, Real.exp_neg, Real.exp_log (div_pos (by exact_mod_cast hn) (roth_pos hn))]
  field_simp [ne_of_gt (roth_pos hn), Nat.cast_ne_zero.mpr hn.ne']

/-- This is the arithmetic input yet to be derived by a complete formalization. -/
def TerminalEstimate : Prop :=
  ∀ t : ℝ, 4 < t → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    Real.log n ≤ C * (2 + deficit n) ^ t

private theorem log_nat_tends :
    Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem positive_power_bound (h : TerminalEstimate) {s : ℝ}
    (hs : 0 < s) (hsq : s < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * (Real.log n) ^ s) := by
  have hinv : (4 : ℝ) < 1/s := (lt_div_iff₀ hs).2 (by linarith)
  obtain ⟨C, hC, hbound⟩ := h (1/s) hinv
  let U : ℝ := C ^ s
  have hU : 0 < U := Real.rpow_pos_of_pos hC _
  have hgrowth : Tendsto (fun n : ℕ => (Real.log n) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp log_nat_tends
  refine ⟨(2*U)⁻¹, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1,
      hgrowth.eventually_ge_atTop (4*U)] with n hn hpos hlarge
  have hn' : 0 < n := hpos
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hpos)
  have hD : 0 ≤ 2 + deficit n := by linarith [deficit_nonneg hn']
  have hpow := Real.rpow_le_rpow hlog hn hs.le
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hD _), ← Real.rpow_mul hD,
    one_div_mul_cancel hs.ne', Real.rpow_one] at hpow
  change (Real.log n) ^ s ≤ U * (2 + deficit n) at hpow
  have hdef : (2*U)⁻¹ * (Real.log n) ^ s ≤ deficit n := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity : 0 < 2*U)).2
    nlinarith [hlarge, hpow]
  rw [roth_eq_exp_neg_deficit hn']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  linarith

/-- The requested inequality follows from the terminal estimate for every real
exponent below one quarter, including nonpositive exponents. -/
theorem quarter_bound_of_terminal_estimate (h : TerminalEstimate) (s : ℝ)
    (hs : s < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * (Real.log n) ^ s) := by
  let t := max s (1/8 : ℝ)
  have ht : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/8) (le_max_right _ _)
  have ht' : t < 1/4 := max_lt hs (by norm_num)
  obtain ⟨c, hc, hbound⟩ := positive_power_bound h ht ht'
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbound, log_nat_tends.eventually_ge_atTop 1] with n hn hlog
  refine hn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _))
    (neg_nonpos_of_nonneg hc.le)

end R3
