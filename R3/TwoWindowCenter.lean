import R3.RecenteredPeak

/-! Simultaneous density on two prescribed windows from one expansion
estimate, with a quantified same-window gain when no common center works. -/

open Finset
open scoped BigOperators Pointwise
namespace R3.TwoWindowCenter
open CyclicExtremizer

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def atCenter (A V : Finset G) (x : G) : ℝ :=
  ((restrictAt A V x).card:ℝ)/V.card

private theorem fiber_sum (A B V D : Finset G) (subset : A ⊆ B)
    (hV : V.Nonempty) (incl : B-V ⊆ D) :
    (A.card:ℝ) ≤ ∑ t ∈ D, atCenter A V t := by
  have eq : restrictAt A B 0 = A := by
    ext x
    simp only [restrictAt,mem_filter, zero_add]
    exact ⟨And.right,fun h => ⟨subset h,h⟩⟩
  have h := RecenteredPeak.count_fibers A B V 0
  rw [eq] at h
  simp only [zero_add] at h
  have h' : A.card*V.card ≤ ∑ t ∈ D, (restrictAt A V t).card :=
    h.trans (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _))
  have r : (A.card:ℝ)*V.card ≤ ∑ t ∈ D, ((restrictAt A V t).card:ℝ) := by exact_mod_cast h'
  have v : (0:ℝ)<V.card := by exact_mod_cast hV.card_pos
  simp only [atCenter,← Finset.sum_div]
  exact (le_div_iff₀ v).2 r

/-- Both local relative densities are at least (1-1/4096) times the
original density, unless one of the prescribed windows has a genuine
factor (1+1/16384) gain. The selected center is an actual group element. -/
theorem common_or_gain (A B V W D : Finset G) (hA : A.Nonempty)
    (hB : B.Nonempty) (hV : V.Nonempty) (hW : W.Nonempty)
    (subset : A ⊆ B) (incV : B-V ⊆ D) (incW : B-W ⊆ D)
    (outer : (D.card:ℝ) ≤ (1+1/100000:ℝ)*B.card) :
    let α : ℝ := (A.card:ℝ)/B.card
    (∃ x ∈ D, (1-1/4096:ℝ)*α ≤ atCenter A V x ∧
                (1-1/4096:ℝ)*α ≤ atCenter A W x) ∨
    (∃ x ∈ D, (1+1/16384:ℝ)*α ≤ atCenter A V x) ∨
    (∃ x ∈ D, (1+1/16384:ℝ)*α ≤ atCenter A W x) := by
  classical
  let α : ℝ := (A.card:ℝ)/B.card
  have b : (0:ℝ)<B.card := by exact_mod_cast hB.card_pos
  have a : 0<α := div_pos (by exact_mod_cast hA.card_pos) b
  have hmass : α*(B.card:ℝ)=A.card := div_mul_cancel₀ _ b.ne'
  change (∃ _, _ ∧ _ ∧ _) ∨ (∃ _, _ ∧ _) ∨ (∃ _, _ ∧ _)
  by_contra bad
  push_neg at bad
  obtain ⟨noc,nov,now⟩ := bad
  have cap (x : G) (hx : x ∈ D) : atCenter A V x + atCenter A W x ≤
      (2+1/16384-1/4096:ℝ)*α := by
    have s := nov x hx
    have t := now x hx
    by_cases hv : (1-1/4096:ℝ)*α ≤ atCenter A V x
    · have hw := noc x hx hv
      linarith
    · linarith
  have lowV := fiber_sum A B V D subset hV incV
  have lowW := fiber_sum A B W D subset hW incW
  have sumcap := sum_le_sum (s := D) cap
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sumcap
  have hh := mul_le_mul_of_nonneg_right outer
    (by positivity : 0 ≤ (2+1/16384-1/4096:ℝ)*α)
  have pos : 0<α*(B.card:ℝ) := mul_pos a b
  nlinarith only [sumcap,lowV,lowW,hh,hmass,pos]

end R3.TwoWindowCenter
