import R3.GuardedRichRestart

/-! Transport a physical guard through an explicit coordinate lookup.
The source and target frames need not have definitionally identical
frequency index types. -/

namespace R3.UniformRichLens
open PhysicalChart (Frame)
variable {n : ℕ} [NeZero n]

theorem guard_compare (F B : Frame n) (p q : ℕ)
    (iota : Fin B.rank→Fin F.rank)
    (phase : ∀ b i, F.freq (iota i) b=B.freq i b)
    (width : ∀ i, F.width (iota i)/p ≤ B.width i/q) :
    guard F p⊆guard B q := by
  intro x hx
  have old:= (Bohr.mem_window (χ:=F.freq) (R:=fun i=>F.width i/p) (x:=x)).mp hx
  apply (Bohr.mem_window (χ:=B.freq) (R:=fun i=>B.width i/q) (x:=x)).mpr
  intro i
  obtain ⟨z,hz,lo,hi⟩:=old (iota i)
  have inc:=width i
  exact ⟨z,hz.trans (phase x i),by omega,by omega⟩

end R3.UniformRichLens
