import R3.PaidOuterBuffer
import R3.PaidTangentRich
import R3.RichMarkEnvelope
import R3.EpochMark
import R3.InitialCubicData
import R3.ResetOrderEnvelope

/-! A rich mark from the physical epoch gives a paid chart gain or a
specific updated prior, with a contracted maximum and a fresh moment. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open PhysicalChart (Frame State GainOn)
open ColdPhysicalState (Node)
open RealShiftLaw (Law Supported)
open RichOrders RichExtraction InitialCubic
variable {N : ℕ} {s : State (2*N+1)}

theorem entry_smoothed (E : SparseFirstLevel.Entry s) (p : Law (ZMod (2*N+1))) :
    ((source E).smooth p).val=conv (normalize (mask (wide E).A)) p.val := by
  rw [RichPhysical.uniform_mask,conv_comm]
  rfl

noncomputable def epochFee (B c m ε old h : ℝ) :=
  2*decisionConst 1 ((⌈1/c⌉₊:ℝ)+1) (B+1)
    (131+(B+1)+3/EpochMark.xmin B c) m (ε/20) (old+2*(h+22))

theorem paid_entry (E : SparseFirstLevel.Entry s) (p : Law (ZMod (2*N+1)))
    (node : Node (2*N+1)) (H J : ℕ) (jp : 0<J)
    {K B c δ L γ ε m old h : ℝ}
    (z : EpochMark.RichCall ((source E).smooth p) (size E) K B c δ L H node)
    (hp : Supported p (PromotedModerate.reserve E.seed.layout))
    (inside : node.C.window⊆PromotedModerate.reserve E.seed.layout)
    (hc : 0<c) (hγ : 0<γ) (ep : 0<ε) (es : ε≤10)
    (j1 : 1≤(z.j:ℝ))
    (large : 4*(Real.log 32+|Real.log (1-1/4096:ℝ)|+γ)≤(c/16)*(z.j:ℝ))
    (pmax : node.P≤(2+s.profile.deficit)^(2+ε/20)) (jP : (z.j:ℝ)≤node.P)
    (rank1 : 1≤s.frame.rank) (rank : node.C.rank=s.frame.rank) (h0 : 0≤h)
    (clock : Real.log ((2*J:ℕ):ℝ)≤h*Real.log (2+s.profile.rank*(2+s.profile.deficit)))
    (width : node.C.logWidth≤s.frame.logWidth+old*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2)
    (m0 : 0≤m) (kL : K≤m*(2+s.profile.deficit)) :
    ∃ V : Frame (2*N+1), FinePhysicalShell.Fine V ∧ V.window⊆guard node.C J ∧
      (GainOn s V (epochFee B c m ε old h) γ ε ∨
      ∃ p' : Law (ZMod (2*N+1)), p'=p.smooth (RealShiftLaw.uniform V.window V.window_nonempty) ∧
        Supported p' (PromotedModerate.reserve E.seed.layout+guard node.C J) ∧
        (∀ y,size E*((source E).smooth p').val y≤Real.exp (K*(2+s.profile.deficit)^(-(ε/20)))) ∧
        z.d*z.j/2 ≤ MixedMoment.energy (size E) (nextOrder z.t z.d (degree (z.q/(z.q-1))))
          (node.law ((source E).smooth p')).val) := by
  let ν := (source E).smooth p
  let S := PromotedModerate.reserve E.seed.layout
  have Wp := size_pos E
  have eqmark : (node.law ν).val=conv (conv (normalize (mask (wide E).A)) p.val) node.aux.val := by
    change conv ((source E).smooth p).val node.aux.val=_
    rw [entry_smoothed]
  have hit : ∀ y∈z.T,Real.exp (z.j:ℝ)≤size E*conv (conv (normalize (mask (wide E).A)) p.val) node.aux.val y := by
    intro y hy
    have v := z.level y hy
    change _≤size E*(node.law ν).val y at v
    rwa [eqmark] at v
  have au : Supported node.aux (RichAnchor.translate node.o S) := by
    intro y hy
    exact RichAnchor.mem_translate.mpr (inside (RichAnchor.mem_translate.mp
      (node.support y (lt_of_le_of_ne (node.aux.nonneg y) (Ne.symm hy)))))
  have volume := physical_mark_volume E.seed.layout (wide E).A z.T (RichAnchor.buffer (outerFrame node.C))
    node.o p node.aux (wide E).live (wide E).contained hp au ((outer_buffer _).trans inside)
    (fun y hy=>pos_of_mul_pos_right ((Real.exp_pos _).trans_le (hit y hy)) Wp.le)
  have v2 : ((z.T+RichAnchor.buffer (outerFrame node.C)).card:ℝ)≤2*size E :=
    volume.trans (mul_le_mul_of_nonneg_right (by norm_num) Wp.le)
  have Bj : 2≤B := z.lowOrder.trans z.boundOrder
  have xp : 0<EpochMark.xmin B c := by
    unfold EpochMark.xmin
    exact lt_min (by positivity) (by positivity)
  have x := xp.trans_le z.minSlope
  have coeff : 131+(B+1)+3/z.x ≤ 131+(B+1)+3/EpochMark.xmin B c := by
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3) xp z.minSlope]
  have d : 0<z.d := (show 0<c/16 by positivity).trans_le z.gap
  have kr : ((degree (z.q/(z.q-1)):ℕ):ℝ)+1≤(⌈1/c⌉₊:ℝ)+1 :=
    by exact_mod_cast Nat.add_le_add_right (ResetOrderEnvelope.degree_upper hc z.conjugate) 1
  have bc := z.size.trans (mul_le_mul_of_nonneg_right (show z.t+1≤B+1 by linarith only [z.boundOrder]) (Nat.cast_nonneg _))
  obtain ⟨V,fv,small,win|⟨cap,energy⟩⟩ := paid_tangent_rich s (wide E) node.C H J jp
    node.o E.seed.center p.val node.aux.val ν.val z.T z.z z.live (by linarith only [z.conjugate,hc])
    p.nonneg node.aux.nonneg p.total node.aux.total (SampleGeometryCost.seed_embed E.seed) (by norm_num) hγ
    (SampleGeometryCost.seed_retained E.seed) j1 d
    (large.trans (mul_le_mul_of_nonneg_right z.gap (Nat.cast_nonneg _))) hit z.size z.rich
    pmax ep es rank1 rank node.fine h0 clock width (by norm_num : (0:ℝ)<2) v2 (by norm_num : (0:ℝ)≤1)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    kr z.jK jP kL (by linarith only [Bj]) m0 x z.maxSlope coeff bc
  · exact ⟨V,fv,small,Or.inl win⟩
  · obtain ⟨p',eq,ps,cp,st⟩ := advance_rejection S (S+guard node.C J) (guard node.C J) V
      (normalize (mask (wide E).A)) p node.aux hp small (fun _ hx=>hx) cap energy
    refine ⟨V,fv,small,Or.inr ⟨p',eq,ps,?_,?_⟩⟩
    · rwa [entry_smoothed]
    · change _≤MixedMoment.energy _ _ (conv ((source E).smooth p').val node.aux.val)
      rwa [entry_smoothed]

end R3.UniformRichLens
