import R3.QuarterCap
import R3.QuarterAllowance
import R3.EpochMark
import R3.PhysicalEpochHistory
import R3.PromotionCarrierWidth
import R3.ActualFirstEpoch
import R3.ModerateSeed
import R3.StoppedWindow

/-! The actual restart state, including the past probability measure, cold trace,
rank/width path, moment order and entropy and cap reserves. -/
open Finset R3.PhysicalChart R3.RealShiftLaw R3.ColdPhysicalState R3.MixedMoment R3.PromotionSchedule
open R3.SparseFirstLevel R3.SampleGeometryCost R3.QuarterEpochBudget R3.PhysicalEpochHistory
namespace R3.QuarterHistory
variable {N : ℕ} {s : State (2*N+1)}

noncomputable def a₀ : ℝ := Real.log (17/16:ℝ)
theorem a₀_pos : 0<a₀ := Real.log_pos (by norm_num)
noncomputable def original (E : Entry s) := uniform (ModerateSeed.A E) (seedState E.seed).live
noncomputable def source (E : Entry s) (past : Law (ZMod (2*N+1))) := (original E).smooth past
noncomputable def L (s : State (2*N+1)) := 2+s.profile.deficit

structure Run (E : Entry s) (c δ : ℝ) (M m : ℕ) where
  t : ℕ
  node : Node (2*N+1)
  past : Law (ZMod (2*N+1))
  coldSteps : ℕ
  path : History E.seed.layout (M+1) coldSteps m (PhysicalEntryNode.state E) node past
  blocks : Trace (PromotionRadiusClock.Block (M+1) (PromotionRadiusClock.callLength c M (L s) a₀))
    m (PhysicalEntryNode.state E) node
  t2 : 2≤t
  order : t≤ResetOrderEnvelope.bound c m
  cap : ∀ z,E.W*(source E past).val z≤Real.exp (QuarterCap.budget (L s) δ m)
  strong : a₀≤energy E.W t (node.law (source E past)).val
  low : L s^2≤node.P
  price : node.P≤allowance c a₀ M (L s) m

noncomputable def initial (E : Entry s) (c δ : ℝ) (M : ℕ) : Run E c δ M 0 := by
  let base := PhysicalEntryNode.state E
  let past := uniform ({0}:Finset (ZMod (2*N+1))) (singleton_nonempty 0)
  have id : source E past=PhysicalEntryNode.source E := by
    apply WeightedWindow.law_ext
    rw [show (source E past).val=(original E).val from smooth_origin (original E)]
    exact (UniformRichLens.uniform_eq (ModerateSeed.A E)).symm
  refine ⟨2,base,past,0,initial_uniform E.seed.layout _ base rfl,.nil _,le_rfl,le_rfl,?_,?_,
    PhysicalEntryNode.reserve E,?_⟩
  · intro z
    rw [id,QuarterCap.initial]
    exact (PhysicalEntryNode.entry_cap E z).trans (Real.exp_le_exp.mpr (ActualFirstEpoch.initial_cap E))
  · rw [id]
    exact PhysicalEntryNode.strength2 E
  · rw [allowance_zero]
    exact le_rfl

/-- Process every permitted number of restarts. The step is invoked at the actual
witness from the previous step, and the last permitted stage must end in a gain. -/
theorem finish {E : Entry s} {c δ : ℝ} {M : ℕ} {goal : Prop}
    (step : ∀ m≤M, Run E c δ M m → goal ∨ (m<M ∧ Nonempty (Run E c δ M (m+1)))) : goal := by
  by_contra h
  have reach : ∀ m≤M, Nonempty (Run E c δ M m) := by
    intro m
    induction m with
    | zero => exact fun _=>⟨initial E c δ M⟩
    | succ m ih =>
      intro hm
      obtain ⟨r⟩:=ih (by omega)
      exact ((step m (by omega) r).resolve_left h).2
  obtain ⟨r⟩ := reach M le_rfl
  exact (lt_irrefl M) ((step M le_rfl r).resolve_left h).1

end R3.QuarterHistory
