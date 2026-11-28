import R3.Terminal

/-!
# Scalar accounting for a finite density-increment iteration

A run records log density deficits, log gains, ranks, and logarithms of inverse
radii. The existence of such a run, the bounds on a single arithmetic
increment, and the terminal progression count are separate inputs.
-/

open Finset Filter
namespace R3.Iteration

/-- Summing scalar one-step cost inequalities in a finite run. -/
theorem sum_step_le {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i < n, f (i + 1) ≤ f i + g i) :
    f n ≤ f 0 + ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hs := h n (Nat.lt_succ_self n)
    rw [sum_range_succ]
    linarith

/-- Real ranks also cover natural ranks through the order-preserving cast. -/
structure Run (n : ℕ) where
  defect : ℕ → ℝ
  gain : ℕ → ℝ
  rank : ℕ → ℝ
  logRadius : ℕ → ℝ
  terminal_defect : 0 ≤ defect n
  drop : ∀ i < n, defect (i + 1) + gain i ≤ defect i

/-- One cannot spend more total log gain than the initial log density deficit. -/
theorem total_gain_le {n : ℕ} (r : Run n) :
    (∑ i ∈ range n, r.gain i) + r.defect n ≤ r.defect 0 := by
  have h := sum_step_le (n := n) (f := r.defect)
    (g := fun i => -r.gain i)
    (fun i hi => by linarith [r.drop i hi])
  simp only [sum_neg_distrib] at h
  linarith

/-- A positive log gain on every increment bounds the length of the run. -/
theorem step_count_le {n : ℕ} (r : Run n) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ i < n, δ ≤ r.gain i) :
    (n : ℝ) ≤ r.defect 0 / δ := by
  apply (le_div_iff₀ hδ).2
  have hs : (∑ _i ∈ range n, δ) ≤ ∑ i ∈ range n, r.gain i :=
    sum_le_sum (fun i hi => h i (mem_range.mp hi))
  simp at hs
  linarith [total_gain_le r, r.terminal_defect]

/-- Rank cost proportional to each gain telescopes without counting increments. -/
theorem terminal_rank_le {n : ℕ} (r : Run n) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ i < n, r.rank (i + 1) ≤ r.rank i + C * r.gain i) :
    r.rank n ≤ r.rank 0 + C * r.defect 0 := by
  have hsum := sum_step_le h
  rw [← mul_sum] at hsum
  apply hsum.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hC
  linarith [total_gain_le r, r.terminal_defect]

/-- Accumulated log inverse radius under a uniform per-increment loss. -/
theorem terminal_radius_le {n : ℕ} (r : Run n) {δ H : ℝ}
    (hδ : 0 < δ) (hH : 0 ≤ H) (hgain : ∀ i < n, δ ≤ r.gain i)
    (h : ∀ i < n, r.logRadius (i + 1) ≤ r.logRadius i + H) :
    r.logRadius n ≤ r.logRadius 0 + (r.defect 0 / δ) * H := by
  have hsum := sum_step_le (n := n) (f := r.logRadius) (g := fun _ => H) h
  simpa using hsum.trans (add_le_add_right
    ((by simpa using mul_le_mul_of_nonneg_right (step_count_le r hδ hgain) hH) :
      (∑ _i ∈ range n, H) ≤ (r.defect 0 / δ) * H) (r.logRadius 0))


/-- The log-squared cost charged for a polynomial-sized radius parameter is
absorbed uniformly in an arbitrary positive power of the initial deficit. -/
theorem log_window_sq_le {L K q e : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hq : 0 ≤ q) (he : 0 < e) :
    (Real.log (2 + K * L^q))^2 ≤
      (Real.log (2 + K) + q/(e/2))^2 * L^e := by
  have hpos : 0 < L := by linarith
  have hpow : 1 ≤ L^q := Real.one_le_rpow hL hq
  have he2 : 0 < e/2 := by linarith
  have hsmall : 1 ≤ L^(e/2) := Real.one_le_rpow hL he2.le
  have hlogK : 0 ≤ Real.log (2+K) := Real.log_nonneg (by linarith)
  have hlog : 0 ≤ Real.log (2+K*L^q) :=
    Real.log_nonneg (by nlinarith [mul_nonneg hK (Real.rpow_nonneg hpos.le q)])
  have hwide : 2 + K * L^q ≤ (2+K)*L^q := by nlinarith
  have hmono := Real.log_le_log (by positivity : 0 < 2 + K*L^q) hwide
  rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hpos q).ne', Real.log_rpow hpos] at hmono
  have hlin : Real.log (2+K*L^q) ≤ (Real.log (2+K) + q/(e/2)) * L^(e/2) := by
    have hu := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hpos.le he2) hq
    have hv := mul_le_mul_of_nonneg_left hsmall hlogK
    calc
      _ ≤ Real.log (2+K) + q * Real.log L := hmono
      _ ≤ Real.log (2+K)*L^(e/2) + q*(L^(e/2)/(e/2)) := by linarith
      _ = _ := by ring
  have hs := pow_le_pow_left₀ hlog hlin 2
  rw [mul_pow] at hs
  have hident : (L^(e/2)) ^ (2 : ℕ) = L^e := by
    rw [pow_two, ← Real.rpow_add hpos]
    congr 1
    ring
  rwa [hident] at hs


private theorem nonincr_at {n : ℕ} {f : ℕ → ℝ}
    (h : ∀ i < n, f (i+1) ≤ f i) (j : ℕ) (hj : j ≤ n) : f n ≤ f j := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    simp [this]
  | succ n ih =>
    rcases lt_or_eq_of_le hj with hj | hj
    · exact (h n (by omega)).trans (ih (fun i hi => h i (by omega)) j (by omega))
    · rw [hj]

/-- The same rank cap holds at every intermediate time, even if the upper
rank budget at successive times happens to decrease. -/
theorem prefix_rank_le {n : ℕ} (r : Run n) {C : ℝ}
    (hC : 0 ≤ C) (hgain : ∀ i < n, 0 ≤ r.gain i)
    (h : ∀ i < n, r.rank (i+1) ≤ r.rank i + C * r.gain i)
    {j : ℕ} (hj : j ≤ n) : r.rank j ≤ r.rank 0 + C * r.defect 0 := by
  have hdef : 0 ≤ r.defect j :=
    r.terminal_defect.trans (nonincr_at
      (fun i hi => by linarith [r.drop i hi, hgain i hi]) j hj)
  let r' : Run j :=
    ⟨r.defect, r.gain, r.rank, r.logRadius, hdef, fun i hi => r.drop i (lt_of_lt_of_le hi hj)⟩
  exact terminal_rank_le r' hC (fun i hi => h i (lt_of_lt_of_le hi hj))

/-- The literal log-squared geometry of an increment yields the polynomial
radius budget once its rank-times-deficit argument is polynomially bounded. -/
theorem radius_le_of_logWindow {n : ℕ} (r : Run n) {δ C K q e L : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hq : 0 ≤ q) (he : 0 < e)
    (hL : 1 ≤ L) (hgain : ∀ i < n, δ ≤ r.gain i)
    (hr : ∀ i < n, 0 ≤ r.rank i)
    (hsize : ∀ i < n, r.rank i * L ≤ K * L ^ q)
    (hstep : ∀ i < n, r.logRadius (i+1) ≤
      r.logRadius i + C * (Real.log (2 + r.rank i * L)) ^ 2) :
    r.logRadius n ≤ r.logRadius 0 +
      (r.defect 0 / δ) * (C * ((Real.log (2+K) + q/(e/2))^2 * L^e)) := by
  apply terminal_radius_le r hδ (by positivity) hgain
  intro i hi
  apply (hstep i hi).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hC
  have hArg : 1 ≤ 2 + r.rank i * L := by
    nlinarith [mul_nonneg (hr i hi) (show 0 ≤ L by linarith)]
  have log_le := Real.log_le_log (by linarith : 0 < 2 + r.rank i * L)
    (add_le_add_right (hsize i hi) 2)
  exact (pow_le_pow_left₀ (Real.log_nonneg hArg) log_le 2).trans (log_window_sq_le hL hK hq he)

/-- Explicit scalar inputs for one finite run. The step log-radius constant
is written as Kδ so that one K can absorb any fixed reciprocal gain floor. -/
structure ArithmeticBounds {n : ℕ} (r : Run n) (L K δ ε logN : ℝ) : Prop where
  initial_defect : r.defect 0 ≤ L
  initial_rank : r.rank 0 ≤ K
  initial_width : 1 + r.logRadius 0 ≤ K
  gain_floor : ∀ i < n, δ ≤ r.gain i
  rank_step : ∀ i < n,
    r.rank (i + 1) ≤ r.rank i + (K * L ^ (2 + ε/2)) * r.gain i
  radius_step : ∀ i < n,
    r.logRadius (i + 1) ≤ r.logRadius i + (K * δ * L ^ (ε/2))
  terminal_width_nonneg : 0 ≤ 1 + r.logRadius n
  terminal_count : logN ≤ K * L + K * (r.rank n * (1 + r.logRadius n))

/-- The product of terminal rank and terminal log inverse radius has exponent
four plus ε under the stated local bounds. All constants are explicit here. -/
theorem quartic_terminal_of_run {n : ℕ} {L K δ ε logN : ℝ}
    (r : Run n) (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (h : ArithmeticBounds r L K δ ε logN) :
    logN ≤ (K + 4*K^3) * L ^ (4 + ε) := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have kpos : 0 ≤ K := by linarith
  have hp (x : ℝ) : 0 ≤ L ^ x := Real.rpow_nonneg hpos.le _
  have hp1 (x : ℝ) (hx : 0 ≤ x) : 1 ≤ L ^ x := Real.one_le_rpow hL hx
  have add_one (x : ℝ) : L ^ x * L = L ^ (x + 1) := by
    rw [Real.rpow_add hpos, Real.rpow_one]
  have hRank : r.rank n ≤ (2*K) * L ^ (3 + ε/2) := by
    calc
      r.rank n ≤ r.rank 0 + (K * L ^ (2 + ε/2)) * r.defect 0 :=
        terminal_rank_le r (mul_nonneg kpos (hp _)) h.rank_step
      _ ≤ K + (K * L ^ (2 + ε/2)) * L := by gcongr <;> first | exact h.initial_rank | exact h.initial_defect
      _ = K + K * L ^ (3 + ε/2) := by
        rw [mul_assoc, add_one]
        ring_nf
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hp1 (3 + ε/2) (by linarith)) kpos]
  have hWidth : 1 + r.logRadius n ≤ (2*K) * L ^ (1 + ε/2) := by
    have hr := terminal_radius_le r hδ (mul_nonneg (mul_nonneg kpos hδ.le) (hp _))
      h.gain_floor h.radius_step
    have hc : r.defect 0 / δ * (K * δ * L ^ (ε/2)) =
        (K * L ^ (ε/2)) * r.defect 0 := by field_simp
    rw [hc] at hr
    calc
      1 + r.logRadius n ≤ (1 + r.logRadius 0) + (K * L ^ (ε/2)) * r.defect 0 := by linarith
      _ ≤ K + (K * L ^ (ε/2)) * L := by gcongr <;> first | exact h.initial_width | exact h.initial_defect
      _ = K + K * L ^ (1 + ε/2) := by rw [mul_assoc, add_one, add_comm (ε/2)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hp1 (1 + ε/2) (by linarith)) kpos]
  have hProd := mul_le_mul hRank hWidth h.terminal_width_nonneg (mul_nonneg (by linarith) (hp _))
  have hadd : L ^ (3 + ε/2) * L ^ (1 + ε/2) = L ^ (4 + ε) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have hbase : L ≤ L ^ (4 + ε) := by
    calc
      L = L ^ (1 : ℝ) := Real.rpow_one L |>.symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    logN ≤ K*L + K*(r.rank n*(1+r.logRadius n)) := h.terminal_count
    _ ≤ K*L^(4+ε) + K*((2*K*L^(3+ε/2))*(2*K*L^(1+ε/2))) :=
      add_le_add (mul_le_mul_of_nonneg_left hbase kpos) (mul_le_mul_of_nonneg_left hProd kpos)
    _ = _ := by linear_combination 4*K^3*hadd


/-- The remaining arithmetic existence hypothesis refers to mathlib's
actual Roth number through R3.deficit. The constants may depend on ε, while
the run and its duration may also depend on N. -/
def ArithmeticRuns : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, ∃ r : Run n,
      ArithmeticBounds r (2 + R3.deficit N) K δ ε (Real.log N)

/-- Existence of bounded arithmetic runs gives exactly the terminal estimate
used in R3.Terminal. -/
theorem terminalEstimate_of_arithmeticRuns (h : ArithmeticRuns) :
    R3.TerminalEstimate := by
  intro t ht
  obtain ⟨K, hK, δ, hδ, hrun⟩ := h (t - 4) (by linarith)
  refine ⟨K + 4*K^3, by positivity, ?_⟩
  filter_upwards [hrun, eventually_ge_atTop 1] with N hN hpos
  obtain ⟨n, r, hr⟩ := hN
  have hL : 1 ≤ 2 + R3.deficit N := by linarith [R3.deficit_nonneg (n := N) hpos]
  have hterm := quartic_terminal_of_run r hL hK hδ (by linarith : 0 ≤ t-4) hr
  rwa [show (4 + (t-4)) = t by ring] at hterm

/-- A conditional bound for the extremal function, combining scalar accounting
and the terminal inversion. No existence of arithmetic runs is asserted. -/
theorem quarter_bound_of_arithmeticRuns (h : ArithmeticRuns) (s : ℝ) (hs : s < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (rothNumberNat N : ℝ) ≤ N * Real.exp (-c * (Real.log N) ^ s) :=
  R3.quarter_bound_of_terminal_estimate (terminalEstimate_of_arithmeticRuns h) s hs

end R3.Iteration
