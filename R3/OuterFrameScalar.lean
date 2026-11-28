import R3.GuardWidthComparison

/-! Frame comparisons with different index types are proved coordinate by
coordinate, before specializing the outer coordinates to a Bohr shell. -/

open Finset
namespace R3.OuterPhysicalFrame
open PhysicalChart (Frame)
open FinePhysicalShell (scaleDiv Fine enlarged)
variable {n : ℕ} [NeZero n]

noncomputable def make (C : Frame n) (D : ℕ) : Frame n where
  rank := C.rank
  freq := C.freq
  width := fun i=>C.width i+C.width i/D
  radius := C.radius
  radius_pos := C.radius_pos
  radius_le := C.radius_le
  fits := fun i => (C.fits i).trans (add_le_add (Nat.cast_le.mpr
    (Nat.le_add_right (C.width i) (C.width i/D))) (le_refl (1:ℝ)))

theorem compare (F B : Frame n) (w : Fin F.rank→ℕ) (r : Fin B.rank→ℕ)
    (iota : Fin B.rank→Fin F.rank) (phase : ∀ b i,F.freq (iota i) b=B.freq i b)
    (sub : ∀ i,w (iota i) ≤r i) :
    Bohr.window F.freq w⊆Bohr.window B.freq r := by
  intro x hx
  have old := (Bohr.mem_window (χ:=F.freq) (R:=w) (x:=x)).mp hx
  apply (Bohr.mem_window (χ:=B.freq) (R:=r) (x:=x)).mpr
  intro i
  obtain ⟨z,hz,lo,hi⟩:=old (iota i)
  have small:=sub i
  exact ⟨z,hz.trans (phase x i),by omega,by omega⟩

theorem double_width (r t J : ℕ) (ht : t≤r) (hj : 0<J) :
    (r+t)/(2*J) ≤ r/J := by
  apply (Nat.le_div_iff_mul_le hj).2
  have h:=Nat.div_mul_le_self (r+t) (2*J)
  have eq : ((r+t)/(2*J))*(2*J)=2*(((r+t)/(2*J))*J) := by ring
  omega

theorem two_shells (r D E : ℕ) (he : 0<E) (hm : 3*E≤D) :
    r+r/D+(r+r/D)/D ≤ r+r/E := by
  let t:=r/D
  let u:=(r+t)/D
  have h1 : t*D≤r := Nat.div_mul_le_self _ _
  have h2 : u*D≤r+t := Nat.div_mul_le_self _ _
  have t0 : t≤r := Nat.div_le_self _ _
  change r+t+u ≤ r+r/E
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le he).2
  have cost : 3*((t+u)*E)≤3*r := calc
    _ = (t+u)*(3*E) := by ring
    _ ≤ (t+u)*D := Nat.mul_le_mul_left _ hm
    _ = t*D+u*D := Nat.add_mul _ _ _
    _ ≤ r+(r+t) := Nat.add_le_add h1 h2
    _ ≤ 3*r := by omega
  omega

end R3.OuterPhysicalFrame
