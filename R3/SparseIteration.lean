import R3.ProtectedFrames
import R3.PhysicalIteration

/-! The remaining local arithmetic hypothesis can be restricted to sparse
protected charts. Dense charts stop unconditionally by a finite order count
and the qualitative Roth theorem. -/

open Filter
namespace R3.DensePhysical

open PhysicalChart (State Frame Transition Many GainOn)
open ReachableArithmetic (Terminal LocalCharge scaleConstant finite_run_from_local)

def ProtectedStep {n : ℕ} [NeZero n] (C γ ε : ℝ) (s t : State n) : Prop :=
  Transition C γ ε s t ∧ Protected t.frame

/-- A one-step estimate still required on the sparse part of the reachable
physical charts, with an actual convolution witness on a protected successor. -/
def SparseLocalArithmetic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, 0 < α ∧ ∃ k : ℕ, ∃ C γ : ℝ,
    6 ≤ C ∧ 2*((k:ℝ)+3) ≤ C ∧ 0 < γ ∧
    ∀ᶠ N : ℕ in atTop, ∀ start : State (2*N+1),
      start.frame = PhysicalChart.fullFrame (2*N+1) → start.A.card = rothNumberNat N →
      ∀ {j s}, PromotionSchedule.Trace (ProtectedStep C γ ε) j start s →
        s.density < α → (Many s k ∨ ∃ B, Protected B ∧ GainOn s B C γ ε)

/-- Enlargement of the scalar coefficient does not enlarge the set of paths
on which arithmetic is assumed. Each previously measured step is repriced
only after the protected physical path has been chosen. -/
private theorem enlarge {p q : ReachableArithmetic.Profile} {C C' γ ε : ℝ} (hC : 0 ≤ C)
    (hC' : 2*C ≤ C') (hγ : 0 ≤ γ) (h : LocalCharge p q C γ ε) : LocalCharge p q C' γ ε := by
  have hg := hγ.trans h.gain_floor
  have hl : 0 < 2+p.deficit := by linarith [p.deficit_nonneg]
  have paid := PromotionSchedule.payment_rank hl hC hg h.rank_payment
  refine ⟨h.gain_floor, Or.inl (paid.trans ?_), h.radius_step.trans ?_⟩
  · gcongr
  · have cc : C ≤ C' := by linarith
    gcongr

theorem promotionRuns_of_sparse (arithmetic : SparseLocalArithmetic) : PromotionSchedule.PromotionRuns := by
  intro ε hε
  obtain ⟨α, hα, k, C, γ, hC, hk, hγ, ev⟩ := arithmetic ε hε
  obtain ⟨D, hD, dense⟩ := uniform_terminal hα
  let P := max (2*C) D
  have hC0 : 0 ≤ C := by linarith
  have hPC : 2*C ≤ P := le_max_left _ _
  have hPD : D ≤ P := le_max_right _ _
  have hP : 1 ≤ P := hD.trans hPD
  have hp1 : (1:ℝ) ≤ 2^(2+3*(ε/20)) := Real.one_le_rpow (by norm_num) (by linarith)
  have hpScale : 1 ≤ scaleConstant P ε := by
    unfold scaleConstant
    nlinarith [mul_le_mul_of_nonneg_left hp1 (by linarith : 0≤8*P)]
  refine ⟨scaleConstant P ε, hpScale, γ, hγ, ?_⟩
  filter_upwards [ev, eventually_ge_atTop 1] with N localExit hN
  obtain ⟨start, hfull, hcard, hdef, hr, hw⟩ := PhysicalChart.exists_full_start N hN
  let L := 2 + R3.deficit N
  have hL : 2 ≤ L := by dsimp [L]; linarith [R3.deficit_nonneg hN]
  apply finite_run_from_local State.profile (ProtectedStep C γ ε) start hL hP hγ hε.le
    hdef (hr.trans_le hP) (hw.trans (by linarith))
  · intro x y edge
    exact enlarge hC0 hPC hγ.le edge.1.2
  · intro j s path
    have erase {j : ℕ} {x y : State (2*N+1)}
        (p : PromotionSchedule.Trace (ProtectedStep C γ ε) j x y) :
        PromotionSchedule.Trace (Transition C γ ε) j x y := by
      induction p with
      | nil => exact .nil _
      | snoc _ edge ih => exact ih.snoc edge.1
    have viable {j : ℕ} {x y : State (2*N+1)} (base : Protected x.frame)
        (p : PromotionSchedule.Trace (ProtectedStep C γ ε) j x y) : Protected y.frame := by
      cases p with
      | nil => exact base
      | snoc _ edge => exact edge.2
    by_cases sparse : s.density < α
    · rcases localExit start hfull hcard path sparse with stop | ⟨B, hB, gain⟩
      · exact Or.inl (PhysicalChart.terminal_of_many hN s (by linarith)
          ((PhysicalChart.deficit_le_of_trace hγ.le (erase path)).trans hdef) (by linarith) (by linarith) stop)
      · obtain ⟨t, ht, edge⟩ := PhysicalChart.transition_on s B hC0 gain
        exact Or.inr ⟨t, edge, ht.symm ▸ hB⟩
    · apply Or.inl
      have prot : Protected start.frame := hfull ▸ full_protected
      have bound := dense (2*N+1) s L (by linarith) (le_of_not_gt sparse) (viable prot path)
      have nc : Real.log (N:ℝ) ≤ Real.log (2*N+1 : ℕ) :=
        Real.log_le_log (by exact_mod_cast hN : (0:ℝ)<N) (by exact_mod_cast (by omega : N ≤ 2*N+1))
      exact nc.trans (bound.trans (add_le_add (mul_le_mul_of_nonneg_right hPD (by linarith))
        (mul_le_mul_of_nonneg_right hPD (mul_nonneg s.profile.rank_nonneg s.profile.width_nonneg))))

/-- Literal conclusion on the interval [1,N]. -/
theorem subquarter_of_sparse (h : SparseLocalArithmetic) {slope : ℝ} (hs : slope < 1/4) :
    IntervalBounds.SetBound slope :=
  (IntervalBounds.setBound_iff slope).mpr
    (Statements.allSubquarter_of_arithmeticRuns (PromotionSchedule.arithmeticRuns_of_promotionRuns
      (promotionRuns_of_sparse h)) slope hs)

end R3.DensePhysical
