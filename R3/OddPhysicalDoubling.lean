import R3.ProtectedGain

/-! The image of an ordinary physical Bohr frame under multiplication by
two in an odd cyclic group has exactly the same certified rank and radius. -/

open Finset
namespace R3.OddPhysicalDoubling
open PhysicalChart (Frame)

private theorem two_inverse (N : ℕ) : (2:ZMod (2*N+1))*((N:ZMod (2*N+1))+1)=1 := by
  calc
    _ = ((2*N+1:ℕ):ZMod (2*N+1))+1 := by push_cast; ring
    _ = 1 := by rw [ZMod.natCast_self,zero_add]

def twice (N : ℕ) : ZMod (2*N+1) ≃+ ZMod (2*N+1) where
  toFun x := x+x
  invFun y := ((N:ZMod (2*N+1))+1)*y
  left_inv x := by
    dsimp only
    rw [← two_mul]
    calc
      _ = (2*((N:ZMod (2*N+1))+1))*x := by ring
      _ = x := by rw [two_inverse,one_mul]
  right_inv x := by dsimp only; rw [← two_mul,← mul_assoc,two_inverse,one_mul]
  map_add' x y := by abel

@[simp] theorem twice_apply {N : ℕ} (x : ZMod (2*N+1)) : twice N x=x+x := rfl

noncomputable def transported {n : ℕ} (e : ZMod n ≃+ ZMod n) (B : Frame n) : Frame n where
  rank := B.rank
  freq := fun i => (B.freq i).comp e.symm.toAddMonoidHom
  width := B.width
  radius := B.radius
  radius_pos := B.radius_pos
  radius_le := B.radius_le
  fits := B.fits

theorem transported_window {n : ℕ} [NeZero n] (e : ZMod n ≃+ ZMod n) (B : Frame n) :
    (transported e B).window = B.window.image e := by
  ext x
  change x ∈ Bohr.window (fun i => (B.freq i).comp e.symm.toAddMonoidHom) B.width ↔ _
  rw [Bohr.mem_window]
  constructor
  · intro h
    apply Finset.mem_image.mpr
    exact ⟨e.symm x, Bohr.mem_window.mpr h,e.apply_symm_apply x⟩
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    intro i
    simpa using Bohr.mem_window.mp hy i

end R3.OddPhysicalDoubling
