import R3.FinePhysicalShell
import R3.OddPhysicalDoubling
import R3.TwoWindowCenter
import R3.LocalizedMidpoint

/-! A single layout of three physical scales. The last frame is transported
by doubling, preserving its volume and rank even at very small digit widths. -/

open Finset
open scoped BigOperators Pointwise
namespace R3.SeedGeometry
open PhysicalChart (Frame State)
open FinePhysicalShell (Layer Fine enlarged scaleDiv)
open OddPhysicalDoubling (twice transported)
open CyclicExtremizer (restrictAt)
open TwoWindowCenter (atCenter)

def divisor (d : ℕ) : ℕ := 8*scaleDiv d
theorem divisor_pos (d : ℕ) : 0 < divisor d := by unfold divisor scaleDiv; positivity

variable {n : ℕ} [NeZero n]
abbrev Stage (B : Frame n) := Layer B (divisor B.rank)

noncomputable def Stage.out {B : Frame n} (U : Stage B) : Frame n :=
  U.frame (divisor_pos B.rank)

theorem Stage.fine_out {B : Frame n} (U : Stage B) : Fine U.out :=
  U.frame_fine (divisor_pos B.rank)

theorem Stage.reserve {B : Frame n} (U : Stage B) (i : Fin B.rank) :
    8*U.w i ≤ B.width i / scaleDiv B.rank := by
  apply (Nat.le_div_iff_mul_le (by unfold scaleDiv; positivity : 0<scaleDiv B.rank)).2
  simpa only [divisor, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using U.bound i

theorem Stage.subwidth {B : Frame n} (U : Stage B) (i : Fin B.rank) : U.w i ≤ B.width i := by
  have := U.reserve i
  have := Nat.div_le_self (B.width i) (scaleDiv B.rank)
  omega

theorem Stage.subset {B : Frame n} (U : Stage B) : U.out.window ⊆ B.window :=
  Bohr.mono B.freq (fun i => U.subwidth i)

theorem Stage.centerSet {B : Frame n} (U : Stage B) : B.window-U.out.window ⊆ enlarged B := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hz
  have s := Bohr.sub_mem (χ := B.freq) (R := B.width) (r := U.w) hx hy
  apply Bohr.mono B.freq (r := fun i => B.width i+U.w i) _ s
  intro i
  change B.width i+U.w i ≤ B.width i+B.width i/scaleDiv B.rank
  have := U.reserve i
  omega

structure Stack (B : Frame n) where
  wide : Stage B
  mid : Stage wide.out
  inner : Stage mid.out

theorem exists_stack (B : Frame n) : Nonempty (Stack B) := by
  obtain ⟨v⟩ := FinePhysicalShell.exists_layer B _ (divisor_pos B.rank)
  obtain ⟨w⟩ := FinePhysicalShell.exists_layer (Stage.out v) _ (divisor_pos _)
  obtain ⟨c⟩ := FinePhysicalShell.exists_layer (Stage.out w) _ (divisor_pos _)
  exact ⟨⟨v,w,c⟩⟩

/-- The center test depends only on the old chart's certified outer shell. -/
theorem Stack.select {s : State n} (q : Stack s.frame) (hFine : Fine s.frame) :
    (∃ x ∈ enlarged s.frame, (1-1/4096:ℝ)*s.density ≤ atCenter s.A q.wide.out.window x ∧
                            (1-1/4096:ℝ)*s.density ≤ atCenter s.A q.mid.out.window x) ∨
    (∃ x ∈ enlarged s.frame, (1+1/16384:ℝ)*s.density ≤ atCenter s.A q.wide.out.window x) ∨
    (∃ x ∈ enlarged s.frame, (1+1/16384:ℝ)*s.density ≤ atCenter s.A q.mid.out.window x) := by
  apply TwoWindowCenter.common_or_gain s.A s.frame.window _ _ _ s.live s.frame.window_nonempty
    q.wide.out.window_nonempty q.mid.out.window_nonempty s.contained q.wide.centerSet _ hFine.1
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hz
  exact q.wide.centerSet (Finset.mem_sub.mpr ⟨x,hx,y,q.mid.subset hy,rfl⟩)

section Odd
variable {N : ℕ} {B : Frame (2*N+1)}
noncomputable def Stack.sample (q : Stack B) : Frame (2*N+1) :=
  transported (twice N) q.inner.out

noncomputable def Stack.outerBox (q : Stack B) : Finset (ZMod (2*N+1)) :=
  (enlarged q.mid.out).image (twice N)

theorem Stack.sample_mem {q : Stack B} {x : ZMod (2*N+1)} (hx : x ∈ q.sample.window) :
    ∃ u ∈ q.inner.out.window, u+u=x := by
  change x ∈ (transported (twice N) q.inner.out).window at hx
  rw [OddPhysicalDoubling.transported_window] at hx
  exact Finset.mem_image.mp hx

theorem Stack.sample_width {q : Stack B} {x : ZMod (2*N+1)} (hx : x ∈ q.sample.window) :
    x ∈ Bohr.window B.freq (fun i => q.inner.w i + q.inner.w i) := by
  obtain ⟨u,hu,rfl⟩ := q.sample_mem hx
  exact Bohr.add_mem (χ := B.freq) (R := q.inner.w) (r := q.inner.w) hu hu

theorem Stack.wide_volume (q : Stack B) : ((enlarged q.wide.out).card:ℝ) ≤
    (1+1/100000:ℝ)*q.wide.out.window.card := q.wide.fine_out.1

theorem Stack.outer_volume (q : Stack B) : (q.outerBox.card:ℝ) ≤
    (1+1/100000:ℝ)*q.mid.out.window.card := by
  unfold Stack.outerBox
  rw [Finset.card_image_of_injective _ (twice N).injective]
  exact q.mid.fine_out.1

theorem Stack.midpoint_cover {q : Stack B} {a x : ZMod (2*N+1)}
    (ha : a ∈ q.mid.out.window) (hx : x ∈ q.wide.out.window) :
    a+a-x ∈ enlarged q.wide.out := by
  have aa := Bohr.add_mem (χ := B.freq) (R := q.mid.w) (r := q.mid.w) ha ha
  have h := Bohr.sub_mem (R := fun i => q.mid.w i+q.mid.w i) (r := q.wide.w) aa hx
  refine Bohr.mono B.freq ?_ h
  intro i
  change q.mid.w i+q.mid.w i+q.wide.w i ≤ q.wide.w i+q.wide.w i/scaleDiv B.rank
  have r : 8*q.mid.w i ≤ q.wide.w i/scaleDiv B.rank := q.mid.reserve i
  omega

theorem Stack.sample_cover {q : Stack B} {x h k : ZMod (2*N+1)}
    (hx : x ∈ q.wide.out.window) (hh : h ∈ q.sample.window) (hk : k ∈ q.sample.window) :
    x+(h-k) ∈ enlarged q.wide.out := by
  have a := Bohr.sub_mem (q.sample_width hh) (q.sample_width hk)
  have b := Bohr.add_mem (χ := B.freq) (R := q.wide.w) hx a
  refine Bohr.mono B.freq ?_ b
  intro i
  change q.wide.w i+((q.inner.w i+q.inner.w i)+(q.inner.w i+q.inner.w i)) ≤
    q.wide.w i+q.wide.w i/scaleDiv B.rank
  have hr : 8*q.mid.w i ≤ q.wide.w i/scaleDiv B.rank := q.mid.reserve i
  have hs : q.inner.w i ≤ q.mid.w i := q.inner.subwidth i
  omega

theorem Stack.outer_cover {q : Stack B} {a x y : ZMod (2*N+1)}
    (ha : a ∈ q.mid.out.window) (hx : x ∈ q.sample.window) (hy : y ∈ q.sample.window) :
    a+a-(x+y) ∈ q.outerBox := by
  obtain ⟨u,hu,rfl⟩ := q.sample_mem hx
  obtain ⟨v,hv,rfl⟩ := q.sample_mem hy
  apply Finset.mem_image.mpr
  refine ⟨a-u-v,?_,by change (a-u-v)+(a-u-v)=_; abel⟩
  have one := Bohr.sub_mem (χ := B.freq) (R := q.mid.w) (r := q.inner.w) ha hu
  have two := Bohr.sub_mem (r := q.inner.w) one hv
  refine Bohr.mono B.freq ?_ two
  intro i
  change q.mid.w i+q.inner.w i+q.inner.w i ≤ q.mid.w i+q.mid.w i/scaleDiv B.rank
  have hr : 8*q.inner.w i ≤ q.mid.w i/scaleDiv B.rank := q.inner.reserve i
  omega

theorem Stack.core_contains {q : Stack B} {x : ZMod (2*N+1)}
    (hx : x ∈ q.wide.out.window) : x ∈ enlarged q.wide.out := by
  exact Bohr.mono B.freq (fun i => Nat.le_add_right (q.wide.w i) _) hx

end Odd
end R3.SeedGeometry
