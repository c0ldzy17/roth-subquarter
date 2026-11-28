import R3.SparseFirstLevel
import R3.ColdFineGeometry
import R3.SampleGeometryCost

/-! Supports, physical caps and unit mass for the initial pair of
laws obtained from the sparse midpoint seed. -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.CyclicExtremizer R3.RichExtraction
open R3.RichAnchor R3.SampleGeometryCost
namespace R3.SparseFirstLevel
variable {N : ℕ} {s : State (2*N+1)}

noncomputable def Entry.P (e : Entry s) : ℝ := Real.log ((e.seed.layout.sample.window.card:ℝ)/e.I.card)
noncomputable def Entry.K (e : Entry s) : ℝ := Real.log (2/s.density)

theorem Entry.P_nonneg (e : Entry s) : 0≤e.P := by
  apply Real.log_nonneg
  apply (one_le_div (Nat.cast_pos.mpr e.live.card_pos)).mpr
  exact_mod_cast card_le_card e.inside

theorem Entry.P_le (e : Entry s) : e.P≤128*(2+s.profile.deficit)^2 := e.cost

theorem Entry.W_pos (e : Entry s) : 0<e.W :=
  Nat.cast_pos.mpr e.seed.layout.wide.out.window_nonempty.card_pos

theorem Entry.source_mass (e : Entry s) : mass e.source=1 :=
  normalize_mass (by rw [mass_mask]; exact Nat.cast_pos.mpr (seed_live e.seed).card_pos)

theorem Entry.aux_mass (e : Entry s) : mass e.aux=1 :=
  normalize_mass (by rw [mass_mask]; exact Nat.cast_pos.mpr e.live.card_pos)

theorem Entry.source_nonneg (e : Entry s) : ∀ z,0≤e.source z := norm_nonneg (mask_nonneg _)
theorem Entry.aux_nonneg (e : Entry s) : ∀ z,0≤e.aux z := norm_nonneg (mask_nonneg _)

private theorem source_point {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (z:G) : RichExtraction.normalize (mask A) z≤1/(A.card:ℝ) := by
  rw [RichExtraction.normalize,mass_mask]
  by_cases hz : z∈A <;> simp [mask,hz]

theorem Entry.source_cap (e : Entry s) (z : ZMod (2*N+1)) : e.W*e.source z≤Real.exp e.K := by
  let A := restrictAt s.A e.seed.layout.wide.out.window e.seed.center
  have den := s.density_pos
  have w := e.W_pos
  have ret := (le_div_iff₀ w).mp e.seed.wideDens
  change (1-1/4096:ℝ)*s.density*e.W≤(A.card:ℝ) at ret
  have half : e.W*s.density≤2*(A.card:ℝ) := by nlinarith only [ret,mul_nonneg den.le w.le]
  have ac := (Nat.cast_pos (α:=ℝ)).mpr (seed_live e.seed).card_pos
  change 0<(A.card:ℝ) at ac
  rw [Entry.K,Real.exp_log (by positivity)]
  apply (mul_le_mul_of_nonneg_left (source_point A z) w.le).trans
  rw [mul_one_div]
  exact (div_le_div_iff₀ ac den).mpr half

theorem Entry.aux_cap (e : Entry s) (z : ZMod (2*N+1)) :
    e.aux z≤Real.exp e.P/(e.seed.layout.sample.window.card:ℝ) := by
  have i := (Nat.cast_pos (α:=ℝ)).mpr e.live.card_pos
  have c := (Nat.cast_pos (α:=ℝ)).mpr e.seed.layout.sample.window_nonempty.card_pos
  rw [Entry.P,Real.exp_log (div_pos c i)]
  apply (source_point _ _).trans_eq
  field_simp

theorem Entry.aux_support (e : Entry s) (z : ZMod (2*N+1)) (hz : 0<e.aux z) :
    z∈translate 0 e.seed.layout.sample.window := by
  rw [mem_translate,sub_zero]
  apply e.inside
  by_contra h
  simp [Entry.aux,RichExtraction.normalize,mask,h] at hz

end R3.SparseFirstLevel
