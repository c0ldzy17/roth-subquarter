import R3.FinePhysicalShell
import R3.AdaptivePhysicalStop

/-! A protected Bohr anchor for a prescribed additive walk.
All shifts in the two entropy budgets fit in one fixed small buffer. -/
open Finset
open scoped Pointwise
namespace R3.RichAnchor
open PhysicalChart (Frame)
open FinePhysicalShell
open AdditivePath (reach)
variable {n : ℕ} [NeZero n]

noncomputable def buffer (C : Frame n) : Finset (ZMod n) :=
  Bohr.window C.freq (fun i => C.width i / scaleDiv C.rank)

theorem reach_in_band (C : Frame n) (w : Fin C.rank → ℕ) (X : Finset (ZMod n))
    (j : ℕ) :
    reach (Bohr.window C.freq w) X j ⊆ X+Bohr.window C.freq (fun i => 2*j*w i) := by
  induction j with
  | zero =>
    intro x hx
    change x ∈ X at hx
    simpa using add_mem_add hx (Bohr.zero_mem C.freq (fun i => 2*0*w i))
  | succ j ih =>
    intro x hx
    obtain ⟨p,hp,d,hd,rfl⟩ := mem_add.mp hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp (ih hp)
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hd
    have delta := Bohr.add_mem hz (Bohr.sub_mem ha hb)
    have hmem : z+(a-b) ∈ Bohr.window C.freq (fun i => 2*(j+1)*w i) :=
      Bohr.mono _ (fun i => by change 2*j*w i+(w i+w i) ≤ 2*(j+1)*w i; nlinarith) delta
    simpa [add_assoc] using add_mem_add hy hmem

def scale (C : Frame n) (t : ℕ) := (6*t+4)*scaleDiv C.rank

theorem scale_pos (C : Frame n) (t : ℕ) : 0 < scale C t := by
  dsimp [scale,scaleDiv]; positivity

/-- Construct the real sampling anchor before selecting X and Y. -/
theorem anchor (C : Frame n) (t : ℕ) :
    ∃ S : Frame n, DensePhysical.Protected S ∧ S.rank=C.rank ∧ S.window ⊆ C.window ∧
      S.radius = C.radius/(narrowCost C.rank (scale C t):ℝ) ∧
      (∀ (X : Finset (ZMod n)) j, j≤3*t+2 →
        reach S.window X j ⊆ X+buffer C) := by
  obtain ⟨layer⟩ := exists_layer C (scale C t) (scale_pos C t)
  let S := layer.frame (scale_pos C t)
  have small (i : Fin C.rank) : (6*t+4)*layer.w i ≤ C.width i/scaleDiv C.rank := by
    apply (Nat.le_div_iff_mul_le (show 0<scaleDiv C.rank by unfold scaleDiv; positivity)).2
    simpa only [scale,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using layer.bound i
  have sub : S.window ⊆ C.window := Bohr.mono _ (fun i => by
    have lim := (small i).trans (Nat.div_le_self _ _)
    exact (Nat.le_mul_of_pos_left (layer.w i) (by omega : 0<6*t+4)).trans lim)
  refine ⟨S,(layer.frame_fine (scale_pos C t)).2,rfl,sub,rfl,?_⟩
  intro X j hj x hx
  obtain ⟨z,hz,d,hd,rfl⟩ := mem_add.mp (reach_in_band C layer.w X j hx)
  exact add_mem_add hz (Bohr.mono _ (fun i =>
    (Nat.mul_le_mul_right (layer.w i) (by omega : 2*j ≤ 6*t+4)).trans (small i)) hd)

noncomputable def translate (a : ZMod n) (X : Finset (ZMod n)) := X.map (Equiv.addRight a).toEmbedding

theorem mem_translate {a x : ZMod n} {X : Finset (ZMod n)} :
    x ∈ translate a X ↔ x-a ∈ X := by
  classical
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    simpa [Equiv.coe_addRight] using hz
  · intro h
    exact mem_map.mpr ⟨x-a,h,by simp⟩

theorem physical_cover (C : Frame n) (a : ZMod n) {x d : ZMod n}
    (hx : x ∈ translate a C.window) (hd : d ∈ buffer C) :
    x+d ∈ translate a (enlarged C) := by
  rw [mem_translate] at hx ⊢
  have h := Bohr.add_mem hx hd
  rw [show x+d-a=x-a+d by abel]
  exact h

theorem translated_volume (C : Frame n) (a : ZMod n) (hf : Fine C) :
    ((translate a (enlarged C)).card:ℝ) ≤ (1+1/100000:ℝ)*C.window.card := by
  simpa only [translate,card_map] using hf.1

end R3.RichAnchor
