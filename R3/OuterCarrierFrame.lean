import R3.OuterPhysicalFrame

namespace R3.UniformRichLens
open PhysicalChart (Frame)
open FinePhysicalShell (Fine enlarged)
variable {n : ℕ} [NeZero n]

noncomputable abbrev outerFrame (C : Frame n) := OuterPhysicalFrame.outer C

theorem outer_window (C : Frame n) : (outerFrame C).window=enlarged C := OuterPhysicalFrame.outer_window C

theorem outer_guard (C : Frame n) (J : ℕ) (jp : 0<J) :
    guard (outerFrame C) (2*J) ⊆ guard C J := OuterPhysicalFrame.guarded C J jp

theorem outer_volume (C : Frame n) (hf : Fine C) :
    (enlarged (outerFrame C)).card ≤ 2*(outerFrame C).window.card :=
  OuterPhysicalFrame.volume C hf

end R3.UniformRichLens
