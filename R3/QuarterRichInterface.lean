import R3.EpochMark
import R3.InitialCubicData
import R3.GuardedPaidDecision
import R3.PromotedEnvelope
open Finset
open scoped Pointwise
namespace R3.QuarterRichInterface
open PhysicalChart (Frame State GainOn)
open ColdPhysicalState (Node)
open RealShiftLaw (Law Supported)
open RichOrders RichExtraction InitialCubic UniformRichLens
def Available (fee : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {N : ℕ} {s : State (2*N+1)} (E : SparseFirstLevel.Entry s) (p : Law (ZMod (2*N+1)))
    (node : Node (2*N+1)) (H J : ℕ) (_jp : 0<J)
    {K B c δ L γ ε m old h : ℝ}
    (z : EpochMark.RichCall ((source E).smooth p) (size E) K B c δ L H node)
    (_hp : Supported p (PromotedModerate.reserve E.seed.layout))
    (_inside : node.C.window⊆PromotedModerate.reserve E.seed.layout)
    (_hc : 0<c) (_hγ : 0<γ) (_ep : 0<ε) (_es : ε≤10)
    (_j1 : 1≤(z.j:ℝ))
    (_large : 4*(Real.log 32+|Real.log (1-1/4096:ℝ)|+γ)≤(c/16)*(z.j:ℝ))
    (_pmax : node.P≤(2+s.profile.deficit)^(2+ε/20)) (_jP : (z.j:ℝ)≤node.P)
    (_rank1 : 1≤s.frame.rank) (_rank : node.C.rank=s.frame.rank) (_h0 : 0≤h)
    (_clock : Real.log ((2*J:ℕ):ℝ)≤h*Real.log (2+s.profile.rank*(2+s.profile.deficit)))
    (_width : node.C.logWidth≤s.frame.logWidth+old*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2)
    (_m0 : 0≤m) (_kL : K≤m*(2+s.profile.deficit)),
    ∃ V : Frame (2*N+1), FinePhysicalShell.Fine V ∧ V.window⊆guard node.C J ∧
      (GainOn s V (fee B c m ε old h) γ ε ∨
      ∃ p' : Law (ZMod (2*N+1)), p'=p.smooth (RealShiftLaw.uniform V.window V.window_nonempty) ∧
        Supported p' (PromotedModerate.reserve E.seed.layout+guard node.C J) ∧
        (∀ y,size E*((source E).smooth p').val y≤Real.exp (K*(2+s.profile.deficit)^(-(ε/20)))) ∧
        z.d*z.j/2 ≤ MixedMoment.energy (size E) (nextOrder z.t z.d (degree (z.q/(z.q-1))))
          (node.law ((source E).smooth p')).val)
end R3.QuarterRichInterface
