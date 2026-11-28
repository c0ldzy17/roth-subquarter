import R3.ActualRichSampler

/-! A rich moment on the physical bin produces a concrete fine Bohr frame
and a restart of the original source. No local sampling oracle is an input.
The gain, level-set cardinality, smoothing kernel and price use this same
returned frame. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichRestart RichOrders
open PhysicalChart (Frame)
variable {n : ℕ} [NeZero n]

theorem genuine_restart (C : Frame n) (a : ZMod n) (source prior aux B : ZMod n → ℝ)
    (T : Finset (ZMod n)) {W q j g U : ℝ} (hq : 1<q) (hw : 0<W) (ht : T.Nonempty)
    (hU : 0<U) (hs : ∀ z,0≤source z) (hp : ∀ z,0≤prior z) (ha : ∀ z,0≤aux z)
    (hb : ∀ z,0≤B z) (mp : mass prior=1) (ma : mass aux=1) (mb : mass B=1)
    (cap : ∀ z,B z≤U) (support : supp B ⊆ RichAnchor.translate a C.window)
    (bin : ∀ z∈T, Real.exp j ≤ W*conv (conv source prior) aux z)
    (rich : Real.log (W/(T.card:ℝ))-j+g ≤ MixedMoment.energy W q (conv (normalize (mask T)) B)) :
    let N := RichAnchor.translate a (FinePhysicalShell.enlarged C)
    let k := degree q
    ∃ V : Frame n, frameBill C (batches (gap T B k W)) (physicalFee C T N B k W U) V ∧
      Restart source prior aux (normalize (mask V.window)) W j g (Real.log (W/(T.card:ℝ))) k := by
  let N := RichAnchor.translate a (FinePhysicalShell.enlarged C)
  let k := degree q
  let bill := frameBill C (batches (gap T B k W)) (physicalFee C T N B k W U)
  let pred := fun K : ZMod n→ℝ => ∃ V : Frame n, bill V ∧ K=normalize (mask V.window)
  have hn : N.Nonempty := ⟨a,RichAnchor.mem_translate.mpr (by rw [sub_self]; exact Bohr.zero_mem _ _)⟩
  have cover (z d : ZMod n) (h : 0<B z) (hd : d∈RichAnchor.buffer C) : z+d∈N :=
    RichAnchor.physical_cover C a (support (mem_filter.mpr ⟨mem_univ _,h⟩)) hd
  have sampler := trial_from_bin C T N B k (degree_pos hq) hw ht hb mb pred (fun V h => ⟨V,h,rfl⟩)
  obtain ⟨K,⟨V,fee,rfl⟩,_,_,_,restart⟩ := rich_from_uniform source prior aux B T N
    (RichAnchor.buffer C) hq hw ht hn hU hs hp ha hb mp ma mb cap cover bin rich pred sampler
  exact ⟨V,fee,restart⟩

end R3.UniformRichLens
