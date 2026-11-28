import R3.Statements

/-! Equivalence of the extremal formulation and the pointwise statement for
sets in the one-based interval. This also relates the literal positive-step
progression hypothesis to mathlib's midpoint formulation. -/

open Filter
namespace R3.IntervalBounds

/-- A nontrivial three-term progression has a first term and a positive step. -/
def ProgressionFree (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ A → a+d ∈ A → a+2*d ∉ A

theorem progressionFree_iff (A : Finset ℕ) :
    ProgressionFree A ↔ ThreeAPFree (A : Set ℕ) := by
  constructor
  · intro h a ha b hb c hc he
    change a ∈ A at ha
    change b ∈ A at hb
    change c ∈ A at hc
    change a + c = b + b at he
    rcases le_total a b with hab | hba
    · by_contra! hn
      have hstep : 0 < b-a := by omega
      apply h a (b-a) hstep ha _ _
      · simpa only [show a+(b-a)=b by omega] using hb
      · simpa only [show a+2*(b-a)=c by omega] using hc
    · by_contra! hn
      have hstep : 0 < b-c := by omega
      apply h c (b-c) hstep hc _ _
      · simpa only [show c+(b-c)=b by omega] using hb
      · simpa only [show c+2*(b-c)=a by omega] using ha
  · intro h a d hd ha hb hc
    have hh := h ha hb hc (show a+(a+2*d)=(a+d)+(a+d) by omega)
    omega

def SetBound (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Ico 1 (N+1) → ProgressionFree A →
      (A.card : ℝ) ≤ (N : ℝ) * Real.exp (-c * (Real.log N)^s)

theorem setBound_iff (s : ℝ) : SetBound s ↔ R3.Statements.FixedPowerUpper s := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨A,hA,hcard,hfree⟩ := addRothNumber_spec (Finset.Ico 1 (n+1))
    rw [R3.oneBased_interval] at hcard
    simpa only [← hcard] using hn A hA ((progressionFree_iff A).mpr hfree)
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with n hn A hA hfree
    have hcard := ((progressionFree_iff A).mp hfree).le_addRothNumber hA
    rw [R3.oneBased_interval] at hcard
    exact (Nat.cast_le.mpr hcard).trans hn

end R3.IntervalBounds
