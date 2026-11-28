import R3.PromotedEnvelope
import R3.TangentRichCharges

/-! A physical high mark of a twice-smoothed source stays in the wide
seed after one further reserved displacement, up to the auxiliary's
original translation. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open PhysicalChart (Frame)
open RealShiftLaw (Law Supported)
open RichExtraction
open PromotedModerate (reserve)
variable {N : ℕ} {B : Frame (2*N+1)}

theorem three_shifts (q : SeedGeometry.Stack B) {A : Finset (ZMod (2*N+1))}
    (ha : A⊆q.wide.out.window) :
    ((A+reserve q)+reserve q)+reserve q ⊆ FinePhysicalShell.enlarged q.wide.out := by
  intro z hz
  obtain ⟨y,hy,c,hc,rfl⟩ := mem_add.mp hz
  obtain ⟨x,hx,b,hb,rfl⟩ := mem_add.mp hy
  obtain ⟨v,hv,a,aa,rfl⟩ := mem_add.mp hx
  have h := Bohr.add_mem (Bohr.add_mem (Bohr.add_mem (ha hv) aa) hb) hc
  apply Bohr.mono B.freq _ h
  intro i
  have mid : 8*q.mid.w i ≤ q.wide.w i/FinePhysicalShell.scaleDiv B.rank := q.mid.reserve i
  have inn : 8*q.inner.w i≤q.mid.w i := (q.inner.reserve i).trans (Nat.div_le_self _ _)
  change q.wide.w i+4*q.inner.w i+4*q.inner.w i+4*q.inner.w i≤
    q.wide.w i+q.wide.w i/FinePhysicalShell.scaleDiv B.rank
  omega

theorem physical_mark_volume (q : SeedGeometry.Stack B) (A T D : Finset (ZMod (2*N+1)))
    (a : ZMod (2*N+1)) (prior aux : Law (ZMod (2*N+1)))
    (live : A.Nonempty) (inside : A⊆q.wide.out.window)
    (hp : Supported prior (reserve q)) (ha : Supported aux (RichAnchor.translate a (reserve q)))
    (hd : D⊆reserve q)
    (positive : ∀ t∈T,0<conv (conv (normalize (mask A)) prior.val) aux.val t) :
    ((T+D).card:ℝ)≤(1+1/100000:ℝ)*q.wide.out.window.card := by
  let u := RealShiftLaw.uniform A live
  have first := RealShiftLaw.smooth_supported u prior A _ (RealShiftLaw.uniform_supported A live) hp
  have twice := RealShiftLaw.smooth_supported (u.smooth prior) aux _ _ first ha
  have eq : ((u.smooth prior).smooth aux).val=conv (conv (normalize (mask A)) prior.val) aux.val := by
    rw [RealShiftLaw.smooth_val,RealShiftLaw.smooth_val,conv_comm aux.val,conv_comm prior.val,uniform_eq]
    rfl
  have inc : T+D⊆RichAnchor.translate a (FinePhysicalShell.enlarged q.wide.out) := by
    intro y hy
    obtain ⟨t,ht,d,dd,rfl⟩ := mem_add.mp hy
    obtain ⟨x,hx,b,hb,rfl⟩ := mem_add.mp (twice t (by rw [eq]; exact (positive t ht).ne'))
    rw [RichAnchor.mem_translate] at hb ⊢
    rw [show x+b+d-a=(x+(b-a))+d by abel]
    exact three_shifts q inside (add_mem_add (add_mem_add hx hb) (hd dd))
  have size := card_le_card inc
  rw [RichAnchor.translate,card_map] at size
  exact (show ((T+D).card:ℝ)≤(FinePhysicalShell.enlarged q.wide.out).card by exact_mod_cast size).trans q.wide_volume

end R3.UniformRichLens
