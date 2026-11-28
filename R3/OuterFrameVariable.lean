import R3.OuterFrameScalar

/-! Frame comparisons with different index types are proved coordinate by
coordinate, before specializing the outer coordinates to a Bohr shell. -/

open Finset
namespace R3.OuterPhysicalFrame
open PhysicalChart (Frame)
open FinePhysicalShell (scaleDiv Fine enlarged)
variable {n : ℕ} [NeZero n]

theorem guarded_base (C : Frame n) (D J : ℕ) (hj : 0<J) :
    UniformRichLens.guard (make C D) (2*J)⊆UniformRichLens.guard C J :=
  UniformRichLens.guard_compare (make C D) C (2*J) J (fun i=>i) (fun _ _=>rfl)
    (fun i=>double_width (C.width i) (C.width i/D) J (Nat.div_le_self _ _) hj)

noncomputable def atDiv (C : Frame n) (D : ℕ) :=
  Bohr.window C.freq (fun i=>C.width i+C.width i/D)

theorem volume_base (C : Frame n) (D E : ℕ) (ep : 0<E) (den : 3*E≤D)
    (hf : (atDiv C E).card ≤2*C.window.card) :
    (atDiv (make C D) D).card ≤ 2*(make C D).window.card := by
  let F:=make C D
  let w : Fin F.rank→ℕ := fun i=>F.width i+F.width i/D
  let t : Fin C.rank→ℕ := fun i=>C.width i+C.width i/E
  have shell : ∀ i : Fin C.rank, w i ≤ t i := fun i=>two_shells (C.width i) D E ep den
  have inc := compare F C w t (fun i=>i) (fun _ _=>rfl) shell
  have low := compare C F C.width F.width (fun i=>i) (fun _ _=>rfl)
    (fun i=>Nat.le_add_right (C.width i) (C.width i/D))
  exact ((card_le_card inc).trans hf).trans (Nat.mul_le_mul_left _ (card_le_card low))

end R3.OuterPhysicalFrame
