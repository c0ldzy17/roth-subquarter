import R3.OuterFrameVariable

namespace R3.OuterPhysicalFrame
open PhysicalChart (Frame)
open FinePhysicalShell (scaleDiv Fine enlarged)
variable {n : ℕ} [NeZero n]

private theorem scalar_exists (d : ℕ) : ∃ D : ℕ, D=scaleDiv d := ⟨_,rfl⟩
noncomputable def divisor (d : ℕ) := Classical.choose (scalar_exists d)
theorem divisor_eq (d : ℕ) : divisor d = scaleDiv d := Classical.choose_spec (scalar_exists d)

noncomputable def outer (C : Frame n) : Frame n := make C (divisor C.rank)

theorem make_rank (C : Frame n) (D : ℕ) : (make C D).rank=C.rank := rfl

theorem enlarged_at (C : Frame n) : enlarged C=atDiv C (scaleDiv C.rank) := rfl

theorem make_window (C : Frame n) (D : ℕ) : (make C D).window=atDiv C D := rfl

theorem outer_window (C : Frame n) : (outer C).window=enlarged C := by
  rw [outer,make_window,enlarged_at,divisor_eq]

theorem guarded (C : Frame n) (J : ℕ) (hj : 0<J) :
    UniformRichLens.guard (outer C) (2*J)⊆UniformRichLens.guard C J := by
  unfold outer
  exact guarded_base C (divisor C.rank) J hj

theorem large_divisor (d : ℕ) : 3*(1024*(d+2))≤divisor d := by
  rw [divisor_eq]
  change 3*(1024*(d+2))≤2000000*(d+2)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by norm_num)

attribute [local irreducible] scaleDiv Bohr.window divisor

theorem volume (C : Frame n) (hf : Fine C) :
    (enlarged (outer C)).card ≤ 2*(outer C).window.card := by
  rw [enlarged_at,outer,make_rank,←divisor_eq]
  have old : (atDiv C (1024*(C.rank+2))).card≤2*C.window.card := hf.2
  exact volume_base C (divisor C.rank) (1024*(C.rank+2)) (by positivity) (large_divisor _) old

end R3.OuterPhysicalFrame
