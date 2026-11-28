import R3.CountingExit
import R3.PeakRestriction
import R3.LocalScale
import R3.IntervalBounds

/-! A reduction of the genuine one-based subquarter assertion to one local
look at a reachable, progression-free cyclic chart. The alternatives involve
the cardinalities of real counting windows or a measured convolution peak. -/

open Filter
namespace R3.PhysicalChart
open ReachableArithmetic

variable {n : ℕ} [NeZero n]

/-- A smoothing window comes with its actual height, rank, and width. -/
def GainOn (s : State n) (B : Frame n) (C γ ε : ℝ) : Prop :=
  ∃ (p : ZMod n → ℝ) (z : ZMod n) (g : ℝ),
    (∀ x, 0 ≤ p x) ∧ RichExtraction.mass p = 1 ∧ 0 < g ∧ γ ≤ Real.log g ∧
    g ≤ (s.frame.window.card:ℝ) * RichExtraction.conv
      (RichExtraction.conv (Bohr.uniform s.A) (Bohr.uniform B.window)) p z ∧
    (B.rank:ℝ)-s.frame.rank ≤ C*(2+s.profile.deficit)^(2+3*(ε/20))*Real.log g ∧
    B.logWidth ≤ s.frame.logWidth + C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2

def MeasuredGain (s : State n) (C γ ε : ℝ) : Prop := ∃ B, GainOn s B C γ ε

/-- A transition keeps the identity of its physical successor and its local
cost at the current density. -/
def Transition (C γ ε : ℝ) (s t : State n) : Prop :=
  (∃ B a live, t = s.next B a live) ∧ LocalCharge s.profile t.profile C γ ε

theorem transition_on (s : State n) (B : Frame n) {C γ ε : ℝ} (hC : 0 ≤ C)
    (gain : GainOn s B C γ ε) : ∃ t, t.frame = B ∧ Transition C γ ε s t := by
  obtain ⟨p,z,g,hp,hm,hg,hfloor,hit,rank,width⟩ := gain
  obtain ⟨a,hlive,hstep⟩ := PeakRestriction.step_of_smoothed_peak s B p hp hm hg z hit
  let t := s.next B a hlive
  refine ⟨t,rfl,⟨B,a,hlive,rfl⟩, hfloor.trans hstep, Or.inl ?_, width⟩
  have hl : (0:ℝ) ≤ 2+s.profile.deficit := by linarith [s.profile.deficit_nonneg]
  exact rank.trans (mul_le_mul_of_nonneg_left hstep (mul_nonneg hC (Real.rpow_nonneg hl _)))

theorem transition_of_gain (s : State n) {C γ ε : ℝ} (hC : 0 ≤ C)
    (gain : MeasuredGain s C γ ε) : ∃ t, Transition C γ ε s t := by
  obtain ⟨B,h⟩ := gain
  obtain ⟨t,_,edge⟩ := transition_on s B hC h
  exact ⟨t,edge⟩

theorem deficit_le_of_trace {C γ ε : ℝ} (hγ : 0 ≤ γ) {j : ℕ}
    {s t : State n} (path : PromotionSchedule.Trace (Transition C γ ε) j s t) :
    t.profile.deficit ≤ s.profile.deficit := by
  induction path with
  | nil => exact le_rfl
  | snoc _ step ih => have h := step.2.gain_floor; linarith

/-- The arithmetic obligation asks only about charts reached from a full
group with the extremal number of points. The two possible conclusions are
an actual progression count or a measured density gain. -/
def LocalArithmetic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∃ C γ : ℝ,
    6 ≤ C ∧ 2*((k:ℝ)+3) ≤ C ∧ 0 < γ ∧
    ∀ᶠ N : ℕ in atTop, ∀ start : State (2*N+1),
      start.frame = fullFrame (2*N+1) → start.A.card = rothNumberNat N →
      ∀ {j s}, PromotionSchedule.Trace (Transition C γ ε) j start s →
        Many s k ∨ MeasuredGain s C γ ε

theorem promotionRuns_of_localArithmetic (h : LocalArithmetic) : PromotionSchedule.PromotionRuns := by
  intro ε he
  obtain ⟨k,C,γ,hC,hk,hγ,ev⟩ := h ε he
  have c1 : 1 ≤ C := by linarith
  have pow1 : (1:ℝ) ≤ 2^(2+3*(ε/20)) := Real.one_le_rpow (by norm_num) (by linarith)
  have sc : 1 ≤ scaleConstant C ε := by
    unfold scaleConstant
    nlinarith only [pow1,c1,mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr pow1)]
  refine ⟨scaleConstant C ε,sc,γ,hγ,?_⟩
  filter_upwards [ev, eventually_ge_atTop 1] with N ar hn
  obtain ⟨s,hfull,hcard,hdef,hr,hw⟩ := exists_full_start N hn
  let L := 2 + R3.deficit N
  have hL : 2 ≤ L := by dsimp [L]; linarith [R3.deficit_nonneg hn]
  apply finite_run_from_local State.profile (Transition C γ ε) s hL c1 hγ he.le hdef
    (hr.trans_le c1) (hw.trans (by linarith))
  · exact fun edge => edge.2
  · intro j t path
    rcases ar s hfull hcard path with stop | gain
    · apply Or.inl
      exact terminal_of_many hn t (by linarith) ((deficit_le_of_trace hγ.le path).trans hdef)
        hC hk stop
    · exact Or.inr (transition_of_gain t (by linarith) gain)

/-- The local physical alternative suffices for every fixed exponent below
one quarter in the literal subset formulation from the question. -/
theorem subquarter_on_interval (h : LocalArithmetic) {slope : ℝ} (hslope : slope < 1/4) :
    IntervalBounds.SetBound slope := by
  apply (IntervalBounds.setBound_iff slope).2
  exact Statements.allSubquarter_of_arithmeticRuns
    (PromotionSchedule.arithmeticRuns_of_promotionRuns (promotionRuns_of_localArithmetic h)) slope hslope

end R3.PhysicalChart
