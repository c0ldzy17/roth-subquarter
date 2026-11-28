import R3.ColdPhysicalState
import R3.EntryPrices

/-! The initial auxiliary and source are a genuine epoch state. Its
carried entropy budget dominates the quadratic density-deficit reserve. -/
open scoped BigOperators
open R3.PhysicalChart R3.FinePhysicalShell R3.SparseFirstLevel R3.RealShiftLaw R3.ColdPhysicalState
open R3.MixedMoment R3.RichExtraction R3.SampleGeometryCost Finset
namespace R3.PhysicalEntryNode
variable {N : ℕ} {s : State (2*N+1)}

noncomputable def source (e : Entry s) : Law (ZMod (2*N+1)) :=
  ⟨e.source,e.source_nonneg,e.source_mass⟩

noncomputable def state (e : Entry s) : Node (2*N+1) where
  C := e.seed.layout.sample
  fine := sample_fine e.seed.layout
  o := 0
  aux := ⟨e.aux,e.aux_nonneg,e.aux_mass⟩
  P := 128*(2+s.profile.deficit)^2
  pos := by positivity
  cap := by
    intro z
    apply (e.aux_cap z).trans
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr e.P_le) (Nat.cast_nonneg _)
  support := e.aux_support

theorem reserve (e : Entry s) : (2+s.profile.deficit)^2≤(state e).P := by
  change _≤128*(2+s.profile.deficit)^2
  nlinarith only [sq_nonneg (2+s.profile.deficit)]

theorem strength2 (e : Entry s) :
    Real.log (17/16:ℝ) ≤ energy e.W 2 ((state e).law (source e)).val := by
  unfold energy
  norm_num only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two,div_one]
  apply Real.log_le_log (by norm_num)
  change 17/16≤(∑ z,(conv e.source e.aux z)^2)*e.W
  rw [mul_comm]
  exact e.energy

theorem entry_cap (e : Entry s) : ∀ z,e.W*(source e).val z≤Real.exp e.K := e.source_cap

end R3.PhysicalEntryNode
