import R3.GenericRichInputs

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

theorem generic_tangent (parent seed : State n) (C O : Frame n) (H J : ℕ) (jp : 0<J)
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
    (hD : 0<D) (volume : ((T+RichAnchor.buffer O).card:ℝ)≤D*seed.frame.window.card)
    (c0 : 0≤c) (cf : Real.log D≤c) (kr : ((degree (q/(q-1)):ℕ):ℝ)+1≤r)
    (jcap : j≤cap) (jP : j≤P) (capL : cap≤m*(2+parent.profile.deficit))
    (a0 : 0≤a) (m0 : 0≤m) (x0 : 0<x) (x1 : x≤1)
    (smax : 131+a+3/x≤s)
    (bprice : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ a*j) (smallO : guard O (2*J)⊆guard C J)
    (rankO : O.rank=C.rank) (widthO : O.logWidth=C.logWidth)
    (charges : 0≤Real.log ((seed.frame.window.card:ℝ)/T.card) →
      supp z.ξ ⊆ RichAnchor.translate (-o) O.window ∧ ∃ U Pa : ℝ,
      0<U ∧ (∀ y,z.ξ y≤U) ∧ 0≤Pa ∧ Real.log (((RichAnchor.translate (-o)
        (FinePhysicalShell.enlarged O)).card:ℝ)*U)≤Pa ∧ Pa≤(131+a+3/x)*P*cap/j) :
    ∃ V : Frame n, FinePhysicalShell.Fine V ∧ V.window⊆guard C J ∧
      (GainOn parent V (2*decisionConst c r a s m (ε/20) (old+2*(h+22))) γ ε ∨
      ((∀ y, (seed.frame.window.card:ℝ)*conv (conv (normalize (mask seed.A)) prior)
          (normalize (mask V.window)) y ≤ Real.exp (cap*(2+parent.profile.deficit)^(-(ε/20)))) ∧
        d*j/2 ≤ MixedMoment.energy (seed.frame.window.card:ℝ) (nextOrder t d (degree (q/(q-1))))
          (conv (conv (conv (normalize (mask seed.A)) prior) (normalize (mask V.window))) aux))) := by
  let W : ℝ := seed.frame.window.card
  have w0 : 0<W := by dsimp [W]; exact_mod_cast seed.frame.window_nonempty.card_pos
  have norm : mass (normalize (mask seed.A))=1 := normalize_mass (by
    rw [mass_mask]; exact_mod_cast seed.live.card_pos)
  have bfloor := height_deficit T _ w0 ht (conv_nonneg (conv_nonneg
    (norm_nonneg (mask_nonneg seed.A)) hp) ha)
    (by rw [mass_conv,mass_conv,norm,mp,ma]; norm_num) bin
  obtain ⟨supp, U,Pa,hu,capB,pp,outer,price⟩ := charges (by linarith only [bfloor,j1])
  have conjugate : 1<q/(q-1) := (one_lt_div₀ (sub_pos.mpr hq)).2 (by linarith only [hq])
  have pos : 0≤131+a+3/x := by positivity
  have pr : Pa≤s*P*cap/j := price.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right smax (by linarith only [j1,jP]))
      (by linarith only [j1,jcap])) (by linarith only [j1]))
  obtain ⟨V,fv,small,res⟩ := paid_guarded_decision parent seed O (2*J)
    (Nat.mul_pos (by decide) jp) (-o) shift prior aux z.ξ T ht conjugate hu hp ha z.nonneg
    mp ma z.total capB supp embed hθ hγ keep j1 d0 large bin defbin rich pmax ep es rank1
    (rankO.trans oldRank) h0 clock (widthO.le.trans width) hD volume c0 cf kr outer pp jcap jP capL a0
    (pos.trans smax) m0 bprice pr
  exact ⟨V,fv,small.trans smallO,res⟩


end R3.UniformRichLens
