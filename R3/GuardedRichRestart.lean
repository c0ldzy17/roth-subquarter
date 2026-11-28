import R3.GenuineRichRestart

/-! The rich restart can be forced into any independently prescribed
coordinate-wise shrinking of its narrow parent. Its entropy costs only
improve, and its aperture price records the extra narrowing explicitly. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichRestart RichOrders
open PhysicalChart (Frame)
open FinePhysicalShell
variable {n : ℕ} [NeZero n]

noncomputable def guard (C : Frame n) (J : ℕ) : Finset (ZMod n) :=
  Bohr.window C.freq (fun i => C.width i/J)

theorem guarded_restart (C : Frame n) (J : ℕ) (hJ : 0<J) (a : ZMod n)
    (source prior aux B : ZMod n → ℝ) (T : Finset (ZMod n)) {W q j g U : ℝ}
    (hq : 1<q) (hw : 0<W) (ht : T.Nonempty) (hU : 0<U) (hs : ∀ z,0≤source z)
    (hp : ∀ z,0≤prior z) (ha : ∀ z,0≤aux z) (hb : ∀ z,0≤B z)
    (mp : mass prior=1) (ma : mass aux=1) (mb : mass B=1) (cap : ∀ z,B z≤U)
    (support : supp B ⊆ RichAnchor.translate a C.window)
    (bin : ∀ z∈T, Real.exp j ≤ W*conv (conv source prior) aux z)
    (rich : Real.log (W/(T.card:ℝ))-j+g ≤ MixedMoment.energy W q (conv (normalize (mask T)) B)) :
    let N := RichAnchor.translate a (enlarged C)
    let k := degree q
    ∃ V C' : Frame n,
      C'.rank = C.rank ∧ C'.radius = C.radius/(narrowCost C.rank J:ℝ) ∧
      RichAnchor.buffer C' ⊆ RichAnchor.buffer C ∧ V.window ⊆ guard C J ∧
      frameBill C' (batches (gap T B k W)) (physicalFee C' T N B k W U) V ∧
      Restart source prior aux (normalize (mask V.window)) W j g (Real.log (W/(T.card:ℝ))) k := by
  obtain ⟨layer⟩ := exists_layer C J hJ
  let C' := layer.frame hJ
  have wi (i : Fin C.rank) : layer.w i ≤ C.width i/J := by
    apply (Nat.le_div_iff_mul_le hJ).2
    simpa only [Nat.mul_comm] using layer.bound i
  have subset : C'.window ⊆ guard C J := Bohr.mono _ wi
  have narrow : RichAnchor.buffer C' ⊆ RichAnchor.buffer C := Bohr.mono _ (fun i =>
    Nat.div_le_div_right ((wi i).trans (Nat.div_le_self ..)))
  let N := RichAnchor.translate a (enlarged C)
  let k := degree q
  let bill := frameBill C' (batches (gap T B k W)) (physicalFee C' T N B k W U)
  let pred := fun K : ZMod n→ℝ => ∃ V : Frame n, bill V ∧ K=normalize (mask V.window)
  have hn : N.Nonempty := ⟨a,RichAnchor.mem_translate.mpr (by rw [sub_self]; exact Bohr.zero_mem _ _)⟩
  have cover (z d : ZMod n) (h : 0<B z) (hd : d∈RichAnchor.buffer C') : z+d∈N :=
    RichAnchor.physical_cover C a (support (mem_filter.mpr ⟨mem_univ _,h⟩)) (narrow hd)
  have sampler := trial_from_bin C' T N B k (degree_pos hq) hw ht hb mb pred (fun V h => ⟨V,h,rfl⟩)
  obtain ⟨K,⟨V,fee,rfl⟩,_,_,_,restart⟩ := rich_from_uniform source prior aux B T N
    (RichAnchor.buffer C') hq hw ht hn hU hs hp ha hb mp ma mb cap cover bin rich pred sampler
  exact ⟨V,C',rfl,rfl,narrow,fee.2.2.1.trans subset,fee,restart⟩

end R3.UniformRichLens
