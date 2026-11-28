import R3.GenericPaidTangent
import R3.ChoiceRichInputs

/-! Charge the rich alternative of the concrete tangent choice directly.
No independent bound for the emitted weighted auxiliary is supplied: the
tangent choice's measured price produces it, including the outer-shell
enlargement. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichOrders
open PhysicalChart (Frame State GainOn)
variable {n : ℕ} [NeZero n]

theorem paid_tangent_rich (parent seed : State n) (C : Frame n) (H J : ℕ) (jp : 0<J)
    (o shift : ZMod n) (prior aux ν : ZMod n→ℝ) (T : Finset (ZMod n))
    {θ P cap j t d γ ε q D c r a m old h x s : ℝ}
    (z : PhysicalRepeatCarrier.Choice C H o T (seed.frame.window.card:ℝ) P cap j x q d ν)
    (ht : T.Nonempty) (hq : 1<q) (hp : ∀ y,0≤prior y) (ha : ∀ y,0≤aux y)
    (mp : mass prior=1) (ma : mass aux=1)
    (embed : ∀ y∈seed.A, y+shift∈parent.A) (hθ : 0<θ) (hγ : 0<γ)
    (keep : θ*parent.density≤seed.density) (j1 : 1≤j) (d0 : 0<d)
    (large : 4*(Real.log 32+|Real.log θ|+γ)≤d*j)
    (bin : ∀ y∈T, Real.exp j ≤ (seed.frame.window.card:ℝ)*
      conv (conv (normalize (mask seed.A)) prior) aux y)
    (defbin : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ (t+1)*j)
    (rich : Real.log ((seed.frame.window.card:ℝ)/T.card)-j+d*j ≤
      MixedMoment.energy (seed.frame.window.card:ℝ) (q/(q-1)) (conv (normalize (mask T)) z.ξ))
    (pmax : P≤(2+parent.profile.deficit)^(2+ε/20)) (ep : 0<ε) (es : ε≤10)
    (rank1 : 1≤parent.frame.rank) (oldRank : C.rank=parent.frame.rank)
    (fc : FinePhysicalShell.Fine C) (h0 : 0≤h)
    (clock : Real.log ((2*J:ℕ):ℝ)≤h*Real.log (2+parent.profile.rank*(2+parent.profile.deficit)))
    (width : C.logWidth≤parent.frame.logWidth+old*Real.log (2+parent.profile.rank*(2+parent.profile.deficit))^2)
    (hD : 0<D) (volume : ((T+RichAnchor.buffer (outerFrame C)).card:ℝ)≤D*seed.frame.window.card)
    (c0 : 0≤c) (cf : Real.log D≤c) (kr : ((degree (q/(q-1)):ℕ):ℝ)+1≤r)
    (jcap : j≤cap) (jP : j≤P) (capL : cap≤m*(2+parent.profile.deficit))
    (a0 : 0≤a) (m0 : 0≤m) (x0 : 0<x) (x1 : x≤1)
    (smax : 131+a+3/x≤s)
    (bprice : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ a*j) :
    ∃ V : Frame n, FinePhysicalShell.Fine V ∧ V.window⊆guard C J ∧
      (GainOn parent V (2*decisionConst c r a s m (ε/20) (old+2*(h+22))) γ ε ∨
      ((∀ y, (seed.frame.window.card:ℝ)*conv (conv (normalize (mask seed.A)) prior)
          (normalize (mask V.window)) y ≤ Real.exp (cap*(2+parent.profile.deficit)^(-(ε/20)))) ∧
        d*j/2 ≤ MixedMoment.energy (seed.frame.window.card:ℝ) (nextOrder t d (degree (q/(q-1))))
          (conv (conv (conv (normalize (mask seed.A)) prior) (normalize (mask V.window))) aux))) :=
  generic_tangent parent seed C (outerFrame C) H J jp o shift prior aux ν T z ht hq hp ha
    mp ma embed hθ hγ keep j1 d0 large bin defbin rich pmax ep es rank1 oldRank fc h0 clock width
    hD volume c0 cf kr jcap jP capL a0 m0 x0 x1 smax bprice (outer_guard C J jp) rfl rfl
    (fun b0=>choice_inputs C H o T ν z fc (j1.trans jP) x0 x1 j1 jP jcap b0 bprice)

end R3.UniformRichLens
