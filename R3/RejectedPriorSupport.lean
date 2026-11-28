import R3.PhysicalColdRepeat
import R3.PromotedEnvelope
import R3.GuardedRichRestart

open Finset
open scoped Pointwise
namespace R3.RejectedPriorSupport
open PhysicalChart (Frame)
open PromotionSchedule (Trace)
open ColdPhysicalState (Node)
open RealShiftLaw (Law Supported)
open PhysicalColdRepeat (Edge)
variable {n : ℕ} [NeZero n]

theorem guard_sub (C : Frame n) (H : ℕ) : ColdFineGeometry.guard C H⊆C.window :=
  Bohr.mono C.freq (r:=fun i=>C.width i/CarrierClock.budget C.rank H) (R:=C.width)
    (fun i=>Nat.div_le_self _ _)

theorem cold_trace {H k : ℕ} {start y : Node n} (p : Trace (Edge H) k start y) :
    y=start ∨ y.C.window⊆ColdFineGeometry.guard start.C H := by
  induction p with
  | nil => exact Or.inl rfl
  | @snoc k x u v path edge ih =>
    right
    have h:=edge.2.2.1
    rcases ih with rfl|old
    · exact h
    · exact h.trans ((guard_sub u.C H).trans old)

theorem rejected_inside {H k J : ℕ} {start y : Node n} (p : Trace (Edge H) k start y)
    (j : CarrierClock.budget start.C.rank H≤J) {V : Frame n}
    (hV : V.window⊆UniformRichLens.guard y.C J) :
    V.window⊆ColdFineGeometry.guard start.C H := by
  rcases cold_trace p with rfl|small
  · apply hV.trans
    exact Bohr.mono y.C.freq (r:=fun i=>y.C.width i/J)
      (R:=fun i=>y.C.width i/CarrierClock.budget y.C.rank H)
      (fun _=>Nat.div_le_div_left j (CarrierClock.budget_pos _ _))
  · apply hV.trans
    apply Finset.Subset.trans _ small
    exact Bohr.mono y.C.freq (r:=fun i=>y.C.width i/J) (R:=y.C.width)
      (fun i=>Nat.div_le_self _ _)

section Odd
variable {N : ℕ} {B : Frame (2*N+1)}
open SeedGeometry (Stack)
open OddPhysicalDoubling (twice)

noncomputable def envelope (q : Stack B) (H t : ℕ) :=
  Bohr.window B.freq (fun i=>t*(2*(q.inner.w i/CarrierClock.budget B.rank H)))

theorem one_shift {q : Stack B} {H : ℕ} :
    ColdFineGeometry.guard q.sample H ⊆ envelope q H 1 := by
  intro x hx
  let w : Fin B.rank → ℕ := fun i=>q.inner.w i/CarrierClock.budget B.rank H
  let χ : Fin B.rank → ZMod (2*N+1) →+ ZMod (2*N+1) :=
    fun i => (B.freq i).comp (twice N).symm.toAddMonoidHom
  let u:=(twice N).symm x
  have raw : x∈Bohr.window χ w := hx
  have props := (Bohr.mem_window (χ:=χ) (R:=w) (x:=x)).mp raw
  have hu : u∈Bohr.window B.freq w := (Bohr.mem_window (χ:=B.freq) (R:=w) (x:=u)).mpr props
  have hs := Bohr.add_mem (χ:=B.freq) (r:=w) (R:=w) hu hu
  have inc (i : Fin B.rank) : w i+w i ≤ 1*(2*w i) := by omega
  have out : u+u∈Bohr.window B.freq (fun i=>1*(2*w i)) := Bohr.mono B.freq inc hs
  have eq : u+u=x := (twice N).apply_symm_apply x
  change x∈Bohr.window B.freq (fun i=>1*(2*w i))
  exact eq ▸ out

theorem enlarge_law (q : Stack B) (H t : ℕ) (P K : Law (ZMod (2*N+1)))
    (hp : Supported P (envelope q H t)) (hk : Supported K (ColdFineGeometry.guard q.sample H)) :
    Supported (P.smooth K) (envelope q H (t+1)) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (RealShiftLaw.smooth_supported P K _ _ hp hk z hz)
  let w := fun i=>2*(q.inner.w i/CarrierClock.budget B.rank H)
  have hx' : x∈Bohr.window B.freq (fun i=>t*w i) := hx
  have hy' : y∈Bohr.window B.freq (fun i=>1*w i) := one_shift hy
  have inc (i : Fin B.rank) : t*w i+1*w i≤(t+1)*w i := by rw [Nat.add_mul]
  exact Bohr.mono B.freq inc (Bohr.add_mem hx' hy')

theorem inside_reserve (q : Stack B) {H t : ℕ} (ht : t≤H) :
    envelope q H t⊆PromotedModerate.reserve q := by
  apply Bohr.mono B.freq
  intro i
  let D:=CarrierClock.budget B.rank H
  have hD : t≤D := by
    have p : 0<FinePhysicalShell.scaleDiv B.rank := by unfold FinePhysicalShell.scaleDiv; positivity
    exact (show t≤H+1 by omega).trans (Nat.le_mul_of_pos_right _ p)
  have h:= (Nat.mul_le_mul_right (q.inner.w i/D) hD).trans (by
    simpa only [Nat.mul_comm D] using Nat.div_mul_le_self (q.inner.w i) D)
  change t*(2*(q.inner.w i/D))≤4*q.inner.w i
  nlinarith only [h,Nat.zero_le (q.inner.w i)]

theorem reject_sequence (q : Stack B) (H : ℕ) (P : ℕ→Law (ZMod (2*N+1)))
    (initial : Supported (P 0) {0})
    (legal : ∀ i<H, ∃ K : Law (ZMod (2*N+1)), Supported K (ColdFineGeometry.guard q.sample H) ∧
      P (i+1)=(P i).smooth K) :
    ∀m≤H, Supported (P m) (PromotedModerate.reserve q) := by
  have h (m : ℕ) (hm : m≤H) : Supported (P m) (envelope q H m) := by
    induction m with
    | zero =>
      intro x hx
      have q0 : x=0 := Finset.mem_singleton.mp (initial x hx)
      subst x
      exact Bohr.zero_mem _ _
    | succ i ih =>
      obtain ⟨K,hk,heq⟩:=legal i (by omega)
      rw [heq]
      exact enlarge_law q H i _ _ (ih (by omega)) hk
  exact fun m hm x hx=>inside_reserve q hm (h m hm x hx)

end Odd
end R3.RejectedPriorSupport
