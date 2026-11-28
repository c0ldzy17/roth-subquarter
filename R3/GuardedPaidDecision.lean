import R3.ChargeRichWitness
import R3.GuardWidth

/-! Fixed-slack rich decision at a physical support-clock stage.
The same accepted or rejected window is small enough to advance the
prescribed one-step support guard. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichOrders RichRestart
open PhysicalChart (Frame State GainOn)
variable {n : ℕ} [NeZero n]

theorem paid_guarded_decision (parent seed : State n) (C : Frame n) (J : ℕ) (jp : 0<J) (a₀ shift : ZMod n)
    (prior aux B : ZMod n→ℝ) (T : Finset (ZMod n))
    {θ P cap j t d γ ε q U D c r Pa a s m old h : ℝ}
    (ht : T.Nonempty) (hq : 1<q) (hu : 0<U) (hp : ∀ z,0≤prior z) (ha : ∀ z,0≤aux z)
    (hb : ∀ z,0≤B z) (mp : mass prior=1) (ma : mass aux=1) (mb : mass B=1)
    (capB : ∀ z,B z≤U) (support : supp B ⊆ RichAnchor.translate a₀ C.window)
    (embed : ∀ y∈seed.A, y+shift ∈ parent.A) (hθ : 0<θ) (hγ : 0<γ)
    (keep : θ*parent.density ≤ seed.density) (j1 : 1≤j) (d0 : 0<d)
    (large : 4*(Real.log 32+|Real.log θ|+γ) ≤ d*j)
    (bin : ∀ z∈T, Real.exp j ≤ (seed.frame.window.card:ℝ)*
      conv (conv (normalize (mask seed.A)) prior) aux z)
    (defbin : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ (t+1)*j)
    (rich : Real.log ((seed.frame.window.card:ℝ)/T.card)-j+d*j ≤
      MixedMoment.energy (seed.frame.window.card:ℝ) q (conv (normalize (mask T)) B))
    (pmax : P≤(2+parent.profile.deficit)^(2+ε/20)) (ep : 0<ε) (es : ε≤10)
    (rank1 : 1≤parent.frame.rank) (oldRank : C.rank=parent.frame.rank)
    (h0 : 0≤h)
    (clock : Real.log (J:ℝ)≤h*Real.log (2+parent.profile.rank*(2+parent.profile.deficit)))
    (width : C.logWidth≤parent.frame.logWidth+old*Real.log (2+parent.profile.rank*(2+parent.profile.deficit))^2)
    (hD : 0<D) (volume : ((T+RichAnchor.buffer C).card:ℝ)≤D*seed.frame.window.card)
    (c0 : 0≤c) (cf : Real.log D≤c) (kr : ((degree q:ℕ):ℝ)+1≤r)
    (outer : Real.log ((RichAnchor.translate a₀ (FinePhysicalShell.enlarged C)).card*U)≤Pa)
    (pa0 : 0≤Pa) (jcap : j≤cap) (jP : j≤P) (capL : cap≤m*(2+parent.profile.deficit))
    (a0 : 0≤a) (s0 : 0≤s) (m0 : 0≤m)
    (bprice : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ a*j)
    (auxprice : Pa≤s*P*cap/j) :
    ∃ V : Frame n, FinePhysicalShell.Fine V ∧ V.window⊆guard C J ∧
      (GainOn parent V (2*decisionConst c r a s m (ε/20) (old+2*(h+22))) γ ε ∨
      ((∀ y, (seed.frame.window.card:ℝ)*conv (conv (normalize (mask seed.A)) prior)
          (normalize (mask V.window)) y ≤ Real.exp (cap*(2+parent.profile.deficit)^(-(ε/20)))) ∧
        d*j/2 ≤ MixedMoment.energy (seed.frame.window.card:ℝ) (nextOrder t d (degree q))
          (conv (conv (conv (normalize (mask seed.A)) prior) (normalize (mask V.window))) aux))) := by
  let W : ℝ := seed.frame.window.card
  let N := RichAnchor.translate a₀ (FinePhysicalShell.enlarged C)
  have w0 : 0<W := by dsimp [W]; exact_mod_cast seed.frame.window_nonempty.card_pos
  obtain ⟨V,C',rk,rad,buffer,guarded,bill,restart⟩ := guarded_restart C J jp a₀
    (normalize (mask seed.A)) prior aux B T hq w0 ht hu (norm_nonneg (mask_nonneg _))
    hp ha hb mp ma mb capB support bin rich
  have np : N.Nonempty := ⟨a₀,RichAnchor.mem_translate.mpr (by rw [sub_self]; exact Bohr.zero_mem _ _)⟩
  have widerank : C'.rank=parent.frame.rank := rk.trans oldRank
  have aperture := guard_width parent C C' J jp oldRank rk h0 width clock rad
  have sub : T+RichAnchor.buffer C' ⊆ T+RichAnchor.buffer C := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact add_mem_add hx (buffer hy)
  have vol : ((T+RichAnchor.buffer C').card:ℝ) ≤ D*W :=
    (show ((T+RichAnchor.buffer C').card:ℝ) ≤ ((T+RichAnchor.buffer C).card:ℝ) by
      exact_mod_cast card_le_card sub).trans volume
  exact ⟨V,bill.1,guarded,charge_witness parent seed C' V N shift prior aux B T
    ht hq hu hp ha hb mp ma mb np embed hθ hγ keep j1 d0 large bin defbin rich pmax ep es
    rank1 widerank aperture hD vol c0 cf kr outer pa0 jcap jP capL a0 s0 m0 bprice auxprice
    bill restart⟩

/-- Factor the true rejected trial into the actual old prior with its
window appended. Any concrete pair of input/output support sets can be
used, including consecutive stages of a support clock. -/
theorem advance_rejection (S S' D : Finset (ZMod n)) (V : Frame n)
    (source : ZMod n→ℝ) (prior aux : RealShiftLaw.Law (ZMod n)) {W c g q : ℝ}
    (pSupp : RealShiftLaw.Supported prior S) (vSupp : V.window⊆D)
    (step : S+D ⊆ S')
    (cap : ∀ y,W*conv (conv source prior.val) (normalize (mask V.window)) y ≤ Real.exp c)
    (new : g≤MixedMoment.energy W q (conv (conv (conv source prior.val)
      (normalize (mask V.window))) aux.val)) :
    ∃ prior' : RealShiftLaw.Law (ZMod n),
      prior'=prior.smooth (RealShiftLaw.uniform V.window V.window_nonempty) ∧
      RealShiftLaw.Supported prior' S' ∧
      (∀ y,W*conv source prior'.val y ≤ Real.exp c) ∧
      g≤MixedMoment.energy W q (conv (conv source prior'.val) aux.val) := by
  let K := RealShiftLaw.uniform V.window V.window_nonempty
  have ks : RealShiftLaw.Supported K D :=
    fun x h => vSupp (RealShiftLaw.uniform_supported V.window V.window_nonempty x h)
  have eq : conv source (prior.smooth K).val = conv (conv source prior.val) (normalize (mask V.window)) := by
    rw [RealShiftLaw.smooth_val,conv_comm K.val prior.val,←conv_assoc,uniform_eq]
    rfl
  have support := RealShiftLaw.smooth_supported prior K S D pSupp ks
  exact ⟨prior.smooth K,rfl,(fun x hx => step (support x hx)),by rwa [eq],by rwa [eq]⟩

end R3.UniformRichLens
