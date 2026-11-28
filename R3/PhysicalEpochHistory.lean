import R3.RejectedPriorSupport

/-! Exact history invariant for interleaved cold and rejected rich outputs.
The number of cold transitions and the number of prior convolutions are
independent indices. A rejected rich call leaves the final cold node in place. -/

open Finset
namespace R3.PhysicalEpochHistory
open PromotionSchedule (Trace)
open ColdPhysicalState (Node)
open PhysicalColdRepeat (Edge)
open PhysicalChart (Frame)
open RealShiftLaw (Law Supported uniform)
open RejectedPriorSupport (envelope)
variable {N : ℕ} {B : Frame (2*N+1)}

theorem append {X : Type*} {E : X→X→Prop} {k l : ℕ} {x y z : X}
    (p : Trace E k x y) (r : Trace E l y z) : Trace E (k+l) x z := by
  induction r with
  | nil => exact p
  | snoc _ e ih => exact (ih p).snoc e

theorem trace_rank {k H : ℕ} {start node : Node (2*N+1)} (p : Trace (Edge H) k start node) :
    node.C.rank=start.C.rank := by
  induction p with
  | nil => rfl
  | snoc _ e ih => exact e.1.trans ih

structure History (q : SeedGeometry.Stack B) (H k m : ℕ) (start node : Node (2*N+1))
    (past : Law (ZMod (2*N+1))) : Prop where
  first : start.C=q.sample
  cold : Trace (Edge H) k start node
  shifts : Supported past (envelope q H m)

theorem initial (q : SeedGeometry.Stack B) (H : ℕ) (start : Node (2*N+1))
    (first : start.C=q.sample) (past : Law (ZMod (2*N+1))) (zero : Supported past {0}) :
    History q H 0 0 start start past := by
  refine ⟨first,.nil _,?_⟩
  intro x hx
  have eq : x=0 := Finset.mem_singleton.mp (zero x hx)
  subst x
  exact Bohr.zero_mem _ _

theorem initial_uniform (q : SeedGeometry.Stack B) (H : ℕ) (start : Node (2*N+1))
    (first : start.C=q.sample) :
    History q H 0 0 start start (uniform {0} (Finset.singleton_nonempty 0)) :=
  initial q H start first _ (RealShiftLaw.uniform_supported _ _)

variable {q : SeedGeometry.Stack B} {H k m : ℕ} {start node : Node (2*N+1)}
    {past : Law (ZMod (2*N+1))}

theorem extend_cold (s : History q H k m start node past) {l : ℕ} {y : Node (2*N+1)}
    (r : Trace (Edge H) l node y) : History q H (k+l) m start y past :=
  ⟨s.first,append s.cold r,s.shifts⟩

theorem inputs (s : History q H k m start node past) (small : m≤H) :
    Supported past (PromotedModerate.reserve q) ∧ node.C.window⊆PromotedModerate.reserve q := by
  refine ⟨fun x hx=>RejectedPriorSupport.inside_reserve q small (s.shifts x hx),?_⟩
  rcases RejectedPriorSupport.cold_trace s.cold with rfl | narrow
  · rw [s.first]; exact PromotedModerate.sample_reserved _
  · have outer := narrow.trans (RejectedPriorSupport.guard_sub start.C H)
    rw [s.first] at outer
    exact outer.trans (PromotedModerate.sample_reserved _)

theorem reject (s : History q H k m start node past) {J : ℕ} (V : Frame (2*N+1))
    (large : CarrierClock.budget node.C.rank H ≤ J)
    (inside : V.window⊆UniformRichLens.guard node.C J) :
    History q H k (m+1) start node (past.smooth (uniform V.window V.window_nonempty)) := by
  have num:=trace_rank s.cold
  rw [num] at large
  have sub:=RejectedPriorSupport.rejected_inside s.cold large inside
  rw [s.first] at sub
  refine ⟨s.first,s.cold,RejectedPriorSupport.enlarge_law q H m _ _ s.shifts ?_⟩
  exact fun x hx=>sub (RealShiftLaw.uniform_supported V.window V.window_nonempty x hx)

theorem after_epoch (s : History q H k m start node past) {l J : ℕ} {y : Node (2*N+1)}
    (r : Trace (Edge H) l node y) (V : Frame (2*N+1)) (large : CarrierClock.budget y.C.rank H ≤ J)
    (inside : V.window⊆UniformRichLens.guard y.C J) :
    History q H (k+l) (m+1) start y (past.smooth (uniform V.window V.window_nonempty)) :=
  reject (extend_cold s r) V large inside

end R3.PhysicalEpochHistory
