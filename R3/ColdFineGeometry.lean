import R3.RichAnchor
import R3.ClockBudget

/-! Direct protected frame for a cold change. Its guard has the same horizon
budget as the physical update sequence; the reflected companion lies in the
one-step enlarged carrier. -/
open Finset
namespace R3.ColdFineGeometry
open PhysicalChart (Frame)
open FinePhysicalShell (Fine scaleDiv narrowCost enlarged)
open RichAnchor (translate mem_translate)
open CarrierClock (budget budget_pos)
variable {n : ℕ} [NeZero n]

noncomputable def guard (C : Frame n) (H : ℕ) : Finset (ZMod n) :=
  Bohr.window C.freq (fun i=>C.width i/budget C.rank H)
noncomputable def reflectCarrier (C : Frame n) (o : ZMod n) := translate (-o) (enlarged C)

theorem frames (C : Frame n) (fine : Fine C) (H : ℕ) (o : ZMod n) :
    ∃ V : Frame n, Fine V ∧ V.rank=C.rank ∧ V.window⊆guard C H ∧
      V.radius=C.radius/(narrowCost C.rank (budget C.rank H):ℕ) ∧
      ((reflectCarrier C o).card:ℝ)≤2*C.window.card ∧
      ∀ y∈V.window,∀ z∈translate o C.window,y-z∈reflectCarrier C o := by
  obtain ⟨v⟩ := FinePhysicalShell.exists_layer C (budget C.rank H) (budget_pos _ _)
  let V := v.frame (budget_pos _ _)
  have inc (i : Fin C.rank) : v.w i≤C.width i/budget C.rank H :=
    (Nat.le_div_iff_mul_le (budget_pos _ _)).mpr (by simpa only [Nat.mul_comm] using v.bound i)
  have incl : V.window⊆guard C H := Bohr.mono _ inc
  have small (i : Fin C.rank) : v.w i≤C.width i/scaleDiv C.rank :=
    (inc i).trans (Nat.div_le_div_left (by unfold budget; exact Nat.le_mul_of_pos_left _ (by omega))
      (by unfold scaleDiv; positivity))
  refine ⟨V,v.frame_fine _,rfl,incl,rfl,?_,?_⟩
  · rw [reflectCarrier,translate,card_map]
    linarith only [fine.1,Nat.cast_nonneg (α:=ℝ) (C.window.card)]
  · intro y hy z hz
    rw [mem_translate] at hz
    rw [reflectCarrier,mem_translate]
    have both := Bohr.sub_mem (χ:=C.freq) (R:=v.w) (r:=C.width) hy hz
    have out := Bohr.mono C.freq (r:=fun i=>v.w i+C.width i)
      (R:=fun i=>C.width i+C.width i/scaleDiv C.rank) (fun i=>by
        simpa only [Nat.add_comm (C.width i)] using Nat.add_le_add_right (small i) (C.width i)) both
    rw [show y-z- -o=y-(z-o) by abel]
    exact out

end R3.ColdFineGeometry
