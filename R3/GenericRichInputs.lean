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

theorem generic_choice (C A : Frame n) (ow : A.window=enlarged C)
    (volume : (enlarged A).card≤2*A.window.card) (H : ℕ) (o : ZMod n) (T : Finset (ZMod n))
    {W P K j x q d a : ℝ} (ν : ZMod n→ℝ)
    (z : PhysicalRepeatCarrier.Choice C H o T W P K j x q d ν)
    (p1 : 1≤P) (jx : 0<x) (x1 : x≤1) (j1 : 1≤j) (jP : j≤P) (jK : j≤K)
    (b0 : 0≤Real.log (W/T.card)) (bd : Real.log (W/T.card)≤a*j) :
    let N := RichAnchor.translate (-o) (enlarged A)
    supp z.ξ ⊆ RichAnchor.translate (-o) A.window ∧ ∃ U Pa : ℝ,
      0<U ∧ (∀ y,z.ξ y≤U) ∧ 0≤Pa ∧ Real.log ((N.card:ℝ)*U)≤Pa ∧
      Pa≤(131+a+3/x)*P*K/j := by
  let E := ColdFineGeometry.reflectCarrier C o
  let N := RichAnchor.translate (-o) (enlarged A)
  have el : E.Nonempty := ⟨-o,RichAnchor.mem_translate.mpr (by rw [sub_self]; exact Bohr.zero_mem _ _)⟩
  have nl : N.Nonempty := ⟨-o,RichAnchor.mem_translate.mpr (by rw [sub_self]; exact Bohr.zero_mem _ _)⟩
  have growth : N.card≤2*E.card := by
    simpa only [N,E,ColdFineGeometry.reflectCarrier,RichAnchor.translate,card_map] using (volume.trans_eq (congrArg (fun X : Finset (ZMod n) => 2*X.card) ow))
  constructor
  · intro y hy
    rw [ow]
    change y∈E
    by_contra hn
    have pp := (mem_filter.mp hy).2
    rw [z.support y hn] at pp
    exact (lt_irrefl _) pp
  · exact tangent_charges E N z.ξ el nl growth p1 jx x1 j1 jP jK b0 bd z.weighted_price


end R3.UniformRichLens
