import R3.Terminal
import Mathlib.Data.ZMod.Basic

/-! The one-based interval embeds in an odd cyclic group without creating any
three-term progressions. This constructs a cyclic representative of an actual
extremizer and counts all ordered progressions in each translated restriction. -/

open Finset
namespace R3.CyclicExtremizer

section Count

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- An ordered progression is specified by its first point and its common
difference. Trivial progressions are included. -/
def progressions (A : Finset G) : Finset (G × G) :=
  (A ×ˢ univ).filter fun t => t.1 + t.2 ∈ A ∧ t.1 + t.2 + t.2 ∈ A

theorem progressions_eq_diagonal (A : Finset G) (h : ThreeAPFree (A : Set G)) :
    progressions A = A ×ˢ ({0} : Finset G) := by
  ext ⟨a,d⟩
  simp only [progressions, mem_filter, mem_product, mem_univ, and_true, mem_singleton]
  constructor
  · rintro ⟨ha, hb, hc⟩
    have hh := h ha hb hc (show a+(a+d+d) = (a+d)+(a+d) by abel)
    exact ⟨ha, by simpa using hh.symm⟩
  · rintro ⟨ha,rfl⟩
    simpa using ha

theorem count_progressions (A : Finset G) (h : ThreeAPFree (A : Set G)) :
    (progressions A).card = A.card := by simp [progressions_eq_diagonal A h]

/-- Translate the next window to zero and retain the points whose translate
belongs to the current progression-free set. -/
def restrictAt (A V : Finset G) (t : G) : Finset G :=
  V.filter fun x => t + x ∈ A

omit [Fintype G] in
theorem free_restrictAt {A : Finset G} (h : ThreeAPFree (A : Set G))
    (V : Finset G) (t : G) : ThreeAPFree (restrictAt A V t : Set G) := by
  intro x hx y hy z hz he
  have hit {w : G} (hw : w ∈ restrictAt A V t) : t+w ∈ A := (mem_filter.mp hw).2
  have eq : (t+x)+(t+z) = (t+y)+(t+y) := by
    calc
      _ = (t+t)+(x+z) := by abel
      _ = (t+t)+(y+y) := by rw [he]
      _ = _ := by abel
  exact add_left_cancel (h (hit hx) (hit hy) (hit hz) eq)

end Count

/-- The residue representatives of the input set on the one-based interval. -/
def embed (N : ℕ) (A : Finset ℕ) : Finset (ZMod (2*N+1)) :=
  A.image fun a : ℕ => (a : ZMod (2*N+1))

private theorem lift_sum {N a b : ℕ} (ha : a < 2*N+1) (hb : b < 2*N+1)
    (h : (a : ZMod (2*N+1)) = (b : ZMod (2*N+1))) : a = b := by
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
    (ZMod.natCast_eq_natCast_iff' a b (2*N+1)).mp h

theorem card_embed {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Ico 1 (N+1)) :
    (embed N A).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have hx' := (mem_Ico.mp (hA hx)).2
  have hy' := (mem_Ico.mp (hA hy)).2
  exact lift_sum (by omega) (by omega) eq

theorem free_embed {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Ico 1 (N+1))
    (hf : ThreeAPFree (A : Set ℕ)) : ThreeAPFree (embed N A : Set (ZMod (2*N+1))) := by
  intro x hx y hy z hz eq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  have upper {w : ℕ} (hw : w ∈ A) : w ≤ N := by
    have := (mem_Ico.mp (hA hw)).2
    omega
  have hsum : a+c = b+b := lift_sum (N := N) (by have := upper ha; have := upper hc; omega)
    (by have := upper hb; omega) (by simpa only [Nat.cast_add] using eq)
  exact congrArg (fun w : ℕ => (w : ZMod (2*N+1))) (hf ha hb hc hsum)

/-- There is an actual cyclic set with the integer extremal cardinality, and
the ordered progression count of every recentered restriction is its cardinality. -/
theorem exists_cyclic_extremizer (N : ℕ) :
    ∃ A : Finset (ZMod (2*N+1)), A.card = rothNumberNat N ∧
      ThreeAPFree (A : Set (ZMod (2*N+1))) ∧ ∀ V t,
      (progressions (restrictAt A V t)).card = (restrictAt A V t).card := by
  obtain ⟨E,hE,hcard,hfree⟩ := addRothNumber_spec (Ico 1 (N+1))
  refine ⟨embed N E, (card_embed hE).trans ?_, free_embed hE hfree, ?_⟩
  · simpa only [R3.oneBased_interval] using hcard
  · exact fun V t => count_progressions _ (free_restrictAt (free_embed hE hfree) V t)

end R3.CyclicExtremizer
