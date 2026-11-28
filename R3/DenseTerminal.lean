import R3.Bohr
import R3.Terminal
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A direct terminal alternative for a progression-free set of bounded-below
density in a Bohr chart. The progression length is chosen only from the
fixed lower density by the qualitative, already formalized Roth theorem. -/

open Finset Filter

namespace R3.DenseTerminal

/-- The admissible length is uniform over all cyclic ambient groups and charts. -/
theorem exists_length {α : ℝ} (hα : 0 < α) :
    ∃ m : ℕ, 0 < m ∧ 2 * (rothNumberNat m : ℝ) < α * m := by
  have soon := R3.qualitative_Roth.eventually_lt_const (by linarith : 0 < α/2)
  have both : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (rothNumberNat m : ℝ)/m < α/2 := by
    filter_upwards [soon, eventually_ge_atTop 1] with m hr hm
    exact ⟨by omega, hr⟩
  obtain ⟨m, hm, hr⟩ := both.exists
  refine ⟨m, hm, ?_⟩
  have h := (div_lt_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)).mp hr
  linarith

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- Count the incidences x+jh in A in both directions. Protected translates
lie in E and an injective arithmetic line meets A at most r₃(m) times. -/
theorem count_lines {m : ℕ} (h : G) (A E : Finset G) (hfree : ThreeAPFree (A : Set G))
    (long : m ≤ addOrderOf h)
    (contain : ∀ j < m, ∀ a ∈ A, a - j • h ∈ E) :
    m * A.card ≤ E.card * rothNumberNat m := by
  classical
  let rel : ℕ → G → Prop := fun j x => x + j • h ∈ A
  have col (j : ℕ) (hj : j ∈ range m) : A.card ≤ (E.bipartiteAbove rel j).card := by
    apply card_le_card_of_injOn (fun a => a-j • h)
    · intro a ha
      exact mem_filter.mpr ⟨contain j (mem_range.mp hj) a ha, by simpa [rel]⟩
    · intro a ha b hb eq
      exact sub_left_injective eq
  have row (x : G) : ((range m).bipartiteBelow rel x).card ≤ rothNumberNat m := by
    let I := (range m).bipartiteBelow rel x
    have hf : ThreeAPFree (I : Set ℕ) := by
      intro a ha b hb c hc habc
      obtain ⟨ham, haA⟩ := mem_filter.mp (show a ∈ I from ha)
      obtain ⟨hbm, hbA⟩ := mem_filter.mp (show b ∈ I from hb)
      obtain ⟨_, hcA⟩ := mem_filter.mp (show c ∈ I from hc)
      have eq : (x+a•h)+(x+c•h) = (x+b•h)+(x+b•h) := by
        have hp := congrArg (fun k : ℕ => k • h) habc
        simp only [add_nsmul] at hp
        abel_nf at hp ⊢
        grind
      have he := hfree haA hbA hcA eq
      exact nsmul_injOn_Iio_addOrderOf ((mem_range.mp ham).trans_le long)
        ((mem_range.mp hbm).trans_le long) (add_left_cancel he)
    exact hf.le_rothNumberNat I (fun _ hj => mem_range.mp (mem_filter.mp hj).1) rfl
  calc
    m*A.card = ∑ _j ∈ range m, A.card := by simp
    _ ≤ ∑ j ∈ range m, (E.bipartiteAbove rel j).card := sum_le_sum col
    _ = ∑ x ∈ E, ((range m).bipartiteBelow rel x).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ ≤ ∑ _x ∈ E, rothNumberNat m := sum_le_sum fun x _ => row x
    _ = _ := by simp

omit [Fintype G] in
/-- A high-density progression-free set excludes every long direction in C. -/
theorem order_lt {m : ℕ} {α : ℝ} (hm : 2*(rothNumberNat m:ℝ) < α*m)
    (A B C : Finset G) (hB : B.Nonempty) (free : ThreeAPFree (A : Set G))
    (density : α * B.card ≤ A.card)
    (protect : ∀ h ∈ C, ∃ E : Finset G, E.card ≤ 2*B.card ∧
      ∀ j < m, ∀ a ∈ A, a - j • h ∈ E) :
    ∀ h ∈ C, addOrderOf h < m := by
  intro h hh
  by_contra! long
  obtain ⟨E, hE, includeLine⟩ := protect h hh
  have count := (count_lines h A E free long includeLine).trans
    (Nat.mul_le_mul_right (rothNumberNat m) hE)
  have countR : (m:ℝ) * A.card ≤ (2*B.card:ℝ) * rothNumberNat m := by exact_mod_cast count
  have hBp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  nlinarith only [countR, mul_lt_mul_of_pos_right hm hBp,
    mul_le_mul_of_nonneg_left density (Nat.cast_nonneg m)]

/-- At most m² elements of a finite cyclic group can have order below m.
This crude polynomial bound avoids factoring the ambient order. -/
theorem few_short_directions [IsAddCyclic G] (C : Finset G) {m : ℕ}
    (short : ∀ h ∈ C, addOrderOf h < m) : C.card ≤ m^2 := by
  classical
  let torsion (j : ℕ) : Finset G := univ.filter fun x => (j+1) • x = 0
  have incl : C ⊆ (range m).biUnion torsion := by
    intro h hh
    have pos := addOrderOf_pos h
    have hg := short h hh
    have eq : addOrderOf h - 1 + 1 = addOrderOf h := by omega
    apply mem_biUnion.mpr
    refine ⟨addOrderOf h - 1, mem_range.mpr (by omega), ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, by simp [eq]⟩
  calc
    C.card ≤ ((range m).biUnion torsion).card := card_le_card incl
    _ ≤ ∑ j ∈ range m, (torsion j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range m, m := by
      apply sum_le_sum
      intro j hj
      exact (IsAddCyclic.card_nsmul_eq_zero_le (by omega : 0 < j+1)).trans
        (by simpa using (mem_range.mp hj : j < m))
    _ = _ := by simp [pow_two]

/-- The chart terminal bound from exact cardinalities in integer-width Bohr
windows. The sole protection input is a finite volume comparison. -/
theorem bohr_narrow_card {Γ : Type*} [Fintype Γ] {n : ℕ} [NeZero n] [IsAddCyclic G]
    (χ : Γ → G →+ ZMod n) (R r : Γ → ℕ) (A : Finset G)
    (hA : A ⊆ Bohr.window χ R) (free : ThreeAPFree (A : Set G))
    {α : ℝ} {m : ℕ} (hm : 2*(rothNumberNat m:ℝ) < α*m)
    (density : α*(Bohr.window χ R).card ≤ A.card)
    (protection : (Bohr.window χ (fun i => R i + m*r i)).card ≤ 2*(Bohr.window χ R).card) :
    (Bohr.window χ r).card ≤ m^2 := by
  have multiples (j : ℕ) {h : G} (hh : h ∈ Bohr.window χ r) :
      j • h ∈ Bohr.window χ (fun i => j * r i) := by
    induction j with
    | zero => simpa using Bohr.zero_mem χ (fun _ => 0)
    | succ j ih =>
      simpa [Nat.succ_mul, succ_nsmul] using Bohr.add_mem ih hh
  have short := order_lt hm A (Bohr.window χ R) (Bohr.window χ r)
    ⟨0, Bohr.zero_mem χ R⟩ free density (by
      intro h hh
      refine ⟨Bohr.window χ (fun i => R i+m*r i), protection, ?_⟩
      intro j hj a ha
      exact Bohr.mono χ (fun i => Nat.add_le_add_left
        (Nat.mul_le_mul_right (r i) hj.le) _) (Bohr.sub_mem (hA ha) (multiples j hh)))
  exact few_short_directions _ short

theorem bohr_terminal {Γ : Type*} [Fintype Γ] {n : ℕ} [NeZero n] [IsAddCyclic G]
    (χ : Γ → G →+ ZMod n) (R r : Γ → ℕ) (A : Finset G)
    (hA : A ⊆ Bohr.window χ R) (free : ThreeAPFree (A : Set G))
    {α : ℝ} {m : ℕ} (hm : 2*(rothNumberNat m:ℝ) < α*m)
    (density : α*(Bohr.window χ R).card ≤ A.card)
    (protection : (Bohr.window χ (fun i => R i + m*r i)).card ≤ 2*(Bohr.window χ R).card) :
    Fintype.card G ≤ (∏ i, ((2*(n-1))/(r i+1)+1)) * m^2 := by
  exact (Bohr.global_packing χ r).trans (Nat.mul_le_mul_left _
    (bohr_narrow_card χ R r A hA free hm density protection))

end R3.DenseTerminal
