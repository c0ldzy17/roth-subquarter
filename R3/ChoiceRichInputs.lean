import R3.GenericRichInputs
import R3.OuterCarrierFrame
import R3.PhysicalRepeatCarrier
import R3.TangentRichCharges
import R3.GuardedPaidDecision

/-! Convert an actual tangent fiber's weighted outer law into every input
of the guarded rich sampler. The enlarged outer frame shares the old
radius and frequency list. Its second shell fits the original coarse
volume bound. -/
open Finset
namespace R3.UniformRichLens
open PhysicalChart (Frame)
open FinePhysicalShell
variable {n : ℕ} [NeZero n]

theorem choice_inputs (C : Frame n) (H : ℕ) (o : ZMod n) (T : Finset (ZMod n))
    {W P K j x q d a : ℝ} (ν : ZMod n→ℝ)
    (z : PhysicalRepeatCarrier.Choice C H o T W P K j x q d ν)
    (fc : Fine C) (p1 : 1≤P) (jx : 0<x) (x1 : x≤1) (j1 : 1≤j) (jP : j≤P) (jK : j≤K)
    (b0 : 0≤Real.log (W/T.card)) (bd : Real.log (W/T.card)≤a*j) :
    let A := outerFrame C
    let N := RichAnchor.translate (-o) (enlarged A)
    supp z.ξ ⊆ RichAnchor.translate (-o) A.window ∧ ∃ U Pa : ℝ,
      0<U ∧ (∀ y,z.ξ y≤U) ∧ 0≤Pa ∧ Real.log ((N.card:ℝ)*U)≤Pa ∧
      Pa≤(131+a+3/x)*P*K/j :=
  generic_choice C (outerFrame C) (outer_window C) (outer_volume C fc) H o T ν z p1 jx x1 j1 jP jK b0 bd

end R3.UniformRichLens
