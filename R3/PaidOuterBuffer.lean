import R3.OuterCarrierFrame
import R3.RichAnchor

/-! The sampling buffer of the enlarged chart lies in the original physical window. -/
namespace R3.UniformRichLens
open PhysicalChart (Frame)
variable {n : ℕ} [NeZero n]

private theorem buffer_guard_two (C : Frame n) : RichAnchor.buffer C ⊆ guard C 2 := by
  apply Bohr.mono C.freq (r := fun i => C.width i / FinePhysicalShell.scaleDiv C.rank)
    (R := fun i => C.width i / 2)
  intro i
  apply Nat.div_le_div_left _ (by decide)
  change 2 ≤ 2000000 * (C.rank + 2)
  exact (by decide : 2 ≤ 2000000).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem guard_in_window (C : Frame n) (j : ℕ) : guard C j ⊆ C.window :=
  Bohr.mono C.freq (r := fun i => C.width i / j) (R := C.width) (fun i => Nat.div_le_self _ _)

theorem outer_buffer (C : Frame n) : RichAnchor.buffer (outerFrame C) ⊆ C.window :=
  ((buffer_guard_two _).trans (outer_guard C 1 (by decide))).trans (guard_in_window C 1)

end R3.UniformRichLens
