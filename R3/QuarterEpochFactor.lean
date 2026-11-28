import R3.PhysicalFullEpoch
import R3.ResetOrderEnvelope

/-! One modulus-independent fee bound for every possible integer start
order before the bounded number of rich source resets. -/
open scoped BigOperators
open Finset R3.PhysicalUpperDescent
namespace R3.QuarterEpochBudget

noncomputable def orderFee (c : ℝ) (M : ℕ) : ℝ :=
  1+∑ i∈range (ResetOrderEnvelope.bound c M+1), maxFee (i:ℝ)^steps (i:ℝ)

noncomputable def coefficient (c a₀ : ℝ) (M : ℕ) : ℝ :=
  orderFee c M*(133+9/(c/16))*max 1 ((1/a₀)^PhysicalFullEpoch.slope c)

theorem slope_nonneg {c : ℝ} (hc : 0<c) (hc' : c≤1/16) :
    0≤PhysicalFullEpoch.slope c := by
  apply div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg _)
  apply (one_le_div (by positivity)).mpr
  linarith

theorem orderFee_one (c : ℝ) (M : ℕ) : 1≤orderFee c M := by
  apply le_add_of_nonneg_right
  exact sum_nonneg (fun i _ => pow_nonneg (maxFee_nonneg i) _)

theorem fee_bound {c : ℝ} {M t : ℕ} (ht : t≤ResetOrderEnvelope.bound c M) :
    maxFee (t:ℝ)^steps (t:ℝ)≤orderFee c M := by
  have h := single_le_sum (f:=fun i : ℕ=>maxFee (i:ℝ)^steps (i:ℝ))
    (fun i _=>pow_nonneg (maxFee_nonneg i) _) (mem_range.mpr (Nat.lt_succ_of_le ht))
  exact h.trans (by unfold orderFee; linarith)

theorem coefficient_one {c a₀ : ℝ} (hc : 0<c) (M : ℕ) : 1≤coefficient c a₀ M := by
  have h : 0<9/(c/16) := by positivity
  have b : 1≤133+9/(c/16) := by linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (orderFee_one c M) b)
    (le_max_left ..)

theorem factor_bound {c a₀ K L : ℝ} {M t : ℕ} (hc : 0<c) (hc' : c≤1/16)
    (ha : 0<a₀) (hl : 1≤L) (hk : 0≤K) (kl : K≤L) (ord : t≤ResetOrderEnvelope.bound c M) :
    PhysicalFullEpoch.factor (t:ℝ) c K a₀ ≤ coefficient c a₀ M*L^PhysicalFullEpoch.slope c := by
  let θ := PhysicalFullEpoch.slope c
  have th : 0≤θ := slope_nonneg hc hc'
  have lo : 0≤L := le_trans zero_le_one hl
  have fac : 1≤L^θ := Real.one_le_rpow hl th
  have b : 0≤133+9/(c/16) := by positivity
  have v : (K/a₀)^θ ≤ (1/a₀)^θ*L^θ := by
    have inc := Real.rpow_le_rpow (div_nonneg hk ha.le) (div_le_div_of_nonneg_right kl ha.le) th
    rw [show L/a₀=(1/a₀)*L by ring,Real.mul_rpow (by positivity) lo] at inc
    exact inc
  have up : max 1 ((K/a₀)^θ) ≤ (max 1 ((1/a₀)^θ))*L^θ :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) fac)
      (v.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg lo _)))
  unfold PhysicalFullEpoch.factor coefficient
  rw [←mul_assoc]
  have hbase := mul_le_mul_of_nonneg_right (fee_bound ord) b
  have goal := mul_le_mul hbase up (zero_le_one.trans (le_max_left ..))
    (mul_nonneg (zero_le_one.trans (orderFee_one c M)) b)
  simpa only [mul_assoc,θ] using goal

end R3.QuarterEpochBudget
