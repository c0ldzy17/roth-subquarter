import R3.PromotionSchedule
import R3.Statements

/-! Construct the global Roth run from one-step estimates on reachable states.
The relation can record the actual progression-free restrictions and their
Bohr sets. In particular no local existence assumption is needed for a state
that cannot be obtained by such restrictions. -/

open Filter
namespace R3.ReachableArithmetic

open PromotionSchedule (Trace Payment LocalBounds)

structure Profile where
  deficit : ℝ
  rank : ℝ
  logRadius : ℝ
  deficit_nonneg : 0 ≤ deficit
  rank_nonneg : 0 ≤ rank
  width_nonneg : 0 ≤ 1 + logRadius

/-- Scalar inequalities supplied by an actual admissible arithmetic successor. -/
structure Charge (p q : Profile) (L C γ ε : ℝ) : Prop where
  gain_floor : γ ≤ p.deficit - q.deficit
  rank_payment : ∃ ℓ : ℝ, 1 ≤ ℓ ∧ ℓ ≤ L ∧
    Payment ℓ (ε / 20) C (q.rank - p.rank) (p.deficit - q.deficit)
  radius_step : q.logRadius ≤ p.logRadius + C * Real.log (2 + p.rank * L) ^ 2

def Terminal (p : Profile) (L C logN : ℝ) : Prop :=
  logN ≤ C * L + C * (p.rank * (1 + p.logRadius))

private theorem trace_drop {S : Type*} {step : S → S → Prop}
    (p : S → Profile) {γ : ℝ} (paid : ∀ {x y}, step x y →
      γ ≤ (p x).deficit - (p y).deficit)
    {n : ℕ} {x y : S} (path : Trace step n x y) :
    (p y).deficit + n * γ ≤ (p x).deficit := by
  induction path with
  | nil x => simp
  | snoc _ edge ih =>
    have h := paid edge
    push_cast
    linarith

/-- Give a finite paid trajectory natural time coordinates without extending its
admissibility claims to indices past the terminal time. -/
private theorem coordinates {S : Type*} {step : S → S → Prop}
    {n : ℕ} {x y : S} (path : Trace step n x y) :
    ∃ f : ℕ → S, f 0 = x ∧ f n = y ∧ ∀ i < n, step (f i) (f (i + 1)) := by
  induction path with
  | nil x => exact ⟨fun _ => x, rfl, rfl, fun i hi => by omega⟩
  | @snoc n x y z path edge ih =>
    obtain ⟨f, hzero, hlast, hedge⟩ := ih
    let g : ℕ → S := fun i => if i = n + 1 then z else f i
    refine ⟨g, by simpa [g] using hzero, by simp [g], ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · have hn : i ≠ n + 1 := by omega
      have hj : i + 1 ≠ n + 1 := by omega
      simpa [g, hn, hj, Nat.ne_of_lt h] using hedge i h
    · have hn : n ≠ n + 1 := by omega
      simpa [g, hn, hlast] using edge

/-- The only alternative required of the number theory is on the endpoint of an
actual paid trajectory. The resulting finite sequence is a literal witness for
the archived PromotionSchedule.LocalBounds. -/
theorem finite_run {S : Type*} (p : S → Profile) (step : S → S → Prop) (start : S)
    {L C γ ε logN : ℝ} (hγ : 0 < γ)
    (initialDeficit : (p start).deficit ≤ L)
    (initialRank : (p start).rank ≤ C)
    (initialWidth : 1 + (p start).logRadius ≤ C)
    (paid : ∀ {x y}, step x y → Charge (p x) (p y) L C γ ε)
    (advance : ∀ {k x}, Trace step k start x →
      Terminal (p x) L C logN ∨ ∃ y, step x y) :
    ∃ n : ℕ, ∃ r : Iteration.Run n, LocalBounds r L C γ ε logN := by
  have partial_run (n : ℕ) :
      (∃ j ≤ n, ∃ y, Trace step j start y ∧ Terminal (p y) L C logN) ∨
      ∃ y, Trace step n start y := by
    induction n with
    | zero => exact Or.inr ⟨start, .nil _⟩
    | succ n ih =>
      rcases ih with ⟨j, hj, y, path, stopBounds⟩ | ⟨x, path⟩
      · exact Or.inl ⟨j, by omega, y, path, stopBounds⟩
      rcases advance path with stopBounds | ⟨y, edge⟩
      · exact Or.inl ⟨n, by omega, x, path, stopBounds⟩
      · exact Or.inr ⟨y, path.snoc edge⟩
  obtain ⟨limit, hlimit⟩ := exists_nat_gt ((p start).deficit / γ)
  have completed : ∃ n, ∃ y, Trace step n start y ∧ Terminal (p y) L C logN := by
    rcases partial_run limit with ⟨n, _, y, path, stopBounds⟩ | ⟨y, path⟩
    · exact ⟨n, y, path, stopBounds⟩
    · have spend := trace_drop p (fun h => (paid h).gain_floor) path
      have impossible := (div_lt_iff₀ hγ).mp hlimit
      linarith [(p y).deficit_nonneg]
  obtain ⟨n, y, path, stopBounds⟩ := completed
  obtain ⟨f, hzero, hlast, hedge⟩ := coordinates path
  let r : Iteration.Run n := {
    defect := fun i => (p (f i)).deficit
    gain := fun i => (p (f i)).deficit - (p (f (i+1))).deficit
    rank := fun i => (p (f i)).rank
    logRadius := fun i => (p (f i)).logRadius
    terminal_defect := (p (f n)).deficit_nonneg
    drop := fun i _ => by linarith }
  refine ⟨n, r, ?_⟩
  constructor
  · simpa [r, hzero] using initialDeficit
  · simpa [r, hzero] using initialRank
  · simpa [r, hzero] using initialWidth
  · exact fun i hi => (paid (hedge i hi)).gain_floor
  · exact fun i _ => (p (f i)).rank_nonneg
  · exact fun i hi => (paid (hedge i hi)).rank_payment
  · exact fun i hi => (paid (hedge i hi)).radius_step
  · exact (p (f n)).width_nonneg
  · simpa [r, hlast, Terminal] using stopBounds

/-- Local alternatives for the extremal input at every sufficiently large N.
The type of the states and the transition relation may depend on N and ε. -/
def ReachableExits : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∃ γ : ℝ, 0 < γ ∧
    ∀ᶠ N : ℕ in atTop, ∃ (S : Type) (p : S → Profile) (step : S → S → Prop) (start : S),
      (p start).deficit ≤ 2 + R3.deficit N ∧ (p start).rank ≤ C ∧
      1 + (p start).logRadius ≤ C ∧
      (∀ {x y}, step x y → Charge (p x) (p y) (2 + R3.deficit N) C γ ε) ∧
      (∀ {k x}, Trace step k start x →
        Terminal (p x) (2 + R3.deficit N) C (Real.log N) ∨ ∃ y, step x y)

theorem promotionRuns_of_reachableExits (h : ReachableExits) : PromotionSchedule.PromotionRuns := by
  intro ε hε
  obtain ⟨C, hC, γ, hγ, hN⟩ := h ε hε
  refine ⟨C, hC, γ, hγ, ?_⟩
  filter_upwards [hN] with N h
  obtain ⟨S, p, step, start, hd, hr, hw, paid, advance⟩ := h
  exact finite_run p step start hγ hd hr hw paid advance

theorem all_subquarter_of_reachableExits (h : ReachableExits) : Statements.AllSubquarterBounds :=
  Statements.allSubquarter_of_arithmeticRuns
    (PromotionSchedule.arithmeticRuns_of_promotionRuns (promotionRuns_of_reachableExits h))

end R3.ReachableArithmetic
