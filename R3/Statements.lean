import R3.Iteration

/-! Exact specifications of the manuscript claim, the constant-coefficient
endpoint, and the original asymptotic-equivalence problem. Each is a mathematical
proposition. Defining a proposition introduces no assumption that it is true. -/

open Filter Asymptotics
namespace R3.Statements

/-- The explicit quantitative statement in Theorem 15 of the manuscript. -/
def ManuscriptBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (Real.log n) ^ (1 / 4 : ℝ) *
      Real.exp (-C * (Real.log (Real.log n)) ^ (2 / 3 : ℝ)) ≤ R3.deficit n

/-- A fixed stretched-exponential upper bound for the integer Roth number. -/
def FixedPowerUpper (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * (Real.log n) ^ s)

/-- The fixed-exponent consequence of the manuscript. -/
def AllSubquarterBounds : Prop := ∀ s : ℝ, s < 1 / 4 → FixedPowerUpper s

/-- The stronger proposed constant-coefficient endpoint. -/
def ConstantQuarterBound : Prop := FixedPowerUpper (1 / 4)

/-- For a specified candidate f, the k=3 asymptotic-equivalence question. -/
def Erdos142ThreeFor (f : ℕ → ℝ) : Prop :=
  (fun n : ℕ => (rothNumberNat n : ℝ)) ~[atTop] f

/-- The current conditional route to the fixed-power estimate. -/
theorem allSubquarter_of_arithmeticRuns (h : R3.Iteration.ArithmeticRuns) :
    AllSubquarterBounds := R3.Iteration.quarter_bound_of_arithmeticRuns h

/-- The error factor displayed in the manuscript tends to zero. -/
theorem loss_tends_to_zero (C : ℝ) (hC : 0 < C) :
    Tendsto (fun n : ℕ =>
      Real.exp (-C * (Real.log (Real.log n)) ^ (2 / 3 : ℝ))) atTop (nhds 0) := by
  have y : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have z := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp y
  have hmul := z.const_mul_atTop hC
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)

/-- The explicit correction in the manuscript suffices for all fixed exponents
strictly below one quarter. This proves an implication between specifications. -/
theorem allSubquarter_of_manuscript (h : ManuscriptBound) : AllSubquarterBounds := by
  obtain ⟨C,hC,hbound⟩ := h
  intro s hs
  refine ⟨1, zero_lt_one, ?_⟩
  have gap : 0 < 1/4-s := sub_pos.mpr hs
  have x : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have y : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp x
  have powgrow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp y
  filter_upwards [hbound, eventually_ge_atTop 1, x.eventually_gt_atTop 1,
    powgrow.eventually_ge_atTop (C/(1/4-s))] with n hbound hn hx hg
  have hy : 0 < Real.log (Real.log n) := Real.log_pos hx
  have hpow : Real.log (Real.log n) ^ (2/3:ℝ) * Real.log (Real.log n) ^ (1/3:ℝ) =
      Real.log (Real.log n) := by
    rw [← Real.rpow_add hy]
    norm_num
  change C/(1/4-s) ≤ Real.log (Real.log n)^(1/3:ℝ) at hg
  have hC' := (div_le_iff₀ gap).mp hg
  have hcontrol : C * Real.log (Real.log n)^(2/3:ℝ) ≤ (1/4-s)*Real.log (Real.log n) := by
    have h := mul_le_mul_of_nonneg_left hC' (Real.rpow_nonneg hy.le (2/3:ℝ))
    nlinarith only [h, congrArg (fun a : ℝ => a*(1/4-s)) hpow]
  have hcomp : (Real.log n)^s ≤ (Real.log n)^(1/4:ℝ) *
      Real.exp (-C * Real.log (Real.log n)^(2/3:ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log n),
      Real.rpow_def_of_pos (by linarith : 0 < Real.log n), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hcontrol]
  rw [R3.roth_eq_exp_neg_deficit (n := n) (by omega), neg_one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hcomp.trans hbound)))
    (Nat.cast_nonneg n)

end R3.Statements
