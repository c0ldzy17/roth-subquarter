import R3.PhysicalHighChoice
import R3.ColdFineGeometry

/-! Both sides of a high-bin decision on a physical state. The retained
uniform fiber is inside a new fine frame with a paid radius. The other
weighted law is supported in the next stage of the carrier clock. -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.FinePhysicalShell R3.ColdFineGeometry R3.RichAnchor
open R3.RichExtraction R3.MixedMoment R3.TangentPayment
open R3.CarrierClock (budget)
namespace R3.PhysicalRepeatCarrier
variable {n : ℕ} [NeZero n]

structure Choice (C : Frame n) (H : ℕ) (o : ZMod n) (T : Finset (ZMod n))
    (W P K j x q d : ℝ) (ν : ZMod n → ℝ) where
  V : Frame n
  fine : Fine V
  rank : V.rank=C.rank
  inside_guard : V.window⊆ColdFineGeometry.guard C H
  radius : V.radius=C.radius/(narrowCost C.rank (budget C.rank H):ℕ)
  ξ : ZMod n → ℝ
  R : Finset (ZMod n)
  nonneg : ∀ z,0≤ξ z
  total : mass ξ=1
  support : ∀ z∉reflectCarrier C o,ξ z=0
  live : R.Nonempty
  inside : R⊆V.window
  weighted_price : ∀ z, ((reflectCarrier C o).card:ℝ)*ξ z ≤
    Real.exp (P+((samples P x j:ℕ):ℝ)*(K-j)+Real.log (W/T.card)+Real.log 128)
  uniform_price : Real.log ((V.window.card:ℝ)/R.card) ≤
    P+((samples P x j:ℕ):ℝ)*(Real.log (W/T.card)-j)+Real.log (W/T.card)+Real.log 128
  inner : (3/4:ℝ)*Real.exp ((1-x)*j) ≤ W*∑ z,
    conv ν (RichExtraction.normalize (mask R)) z*conv (RichExtraction.normalize (mask T)) ξ z
  decision :
    Real.log (W/T.card)-j+d*j ≤ energy W (q/(q-1)) (conv (RichExtraction.normalize (mask T)) ξ) ∨
    q*(1-x)*j-(Real.log (W/T.card)-j)-d*j+q*Real.log (3/4:ℝ) ≤
      (q-1)*energy W q (conv ν (RichExtraction.normalize (mask R)))

theorem select (C : Frame n) (fc : Fine C) (H : ℕ) (o : ZMod n)
    (T : Finset (ZMod n)) (ν a : ZMod n → ℝ) {W P K j x q d : ℝ}
    (hT : T.Nonempty) (hW : 0<W) (hν : ∀z,0≤ν z) (mν : mass ν=1)
    (hK : ∀z,W*ν z≤Real.exp K) (ha : ∀z,0≤a z) (hm : mass a=1)
    (cap : ∀z,a z ≤ Real.exp P/(C.window.card:ℝ))
    (support : ∀ z,0<a z → z∈translate o C.window)
    (bin : ∀t∈T,Real.exp j ≤ W*conv ν a t) (hP : 0≤P) (hj : 0<j)
    (hx : 0<x) (hx' : x≤1) (hq : 1<q) :
    Nonempty (Choice C H o T W P K j x q d ν) := by
  obtain ⟨V,fv,rank,guard,rad,vol,cover⟩ := ColdFineGeometry.frames C fc H o
  have U : (reflectCarrier C o).Nonempty := by
    exact ⟨-o,by rw [reflectCarrier,mem_translate,sub_self]; exact Bohr.zero_mem _ _⟩
  obtain ⟨ξ,R,nn,mt,sp,live,sub,pc,rc,inner,decision⟩ := PhysicalHighChoice.select
    (reflectCarrier C o) V.window C.window T ν a U V.window_nonempty
    C.window_nonempty hT hW hν mν hK ha hm cap vol
    (fun y hy z hz=>cover y hy z (support z hz)) bin hP hj hx hx' hq (d:=d)
  exact ⟨⟨V,fv,rank,guard,rad,ξ,R,nn,mt,sp,live,sub,pc,rc,inner,decision⟩⟩

end R3.PhysicalRepeatCarrier
