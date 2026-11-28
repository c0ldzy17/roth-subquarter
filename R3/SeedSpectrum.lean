import R3.Averaging
import R3.CharacterBudget

/-! The relative dimension of the conditional spectrum of the actual
compatible anchors in the finite additive sampling experiment. -/

open scoped BigOperators Pointwise
open Finset
namespace R3.SeedSpectrum

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The mean squared absolute Fourier coefficient of the compatible anchors,
weighted by their actual observation probabilities. -/
noncomputable def seedSymbol (S B : Finset G) (m : ℕ) (φ : G → ℂ) : ℝ :=
  (∑ v : Fin m → ↥(B-S), ((R3.posteriorSeeds S B m v).card : ℝ) *
    ‖(∑ s ∈ R3.posteriorSeeds S B m v, φ (s:G)) /
        ((R3.posteriorSeeds S B m v).card : ℂ)‖^2) /
    ((S.card : ℝ) * (B.card : ℝ)^m)

private noncomputable def uniform {X : Type*} [DecidableEq X] (F : Finset X) (x : X) : ℝ :=
  if x ∈ F then (F.card : ℝ)⁻¹ else 0

private theorem uniform_mass {X : Type*} [Fintype X] [DecidableEq X] (F : Finset X)
    (hn : F.Nonempty) : ∑ x, uniform F x = 1 := by
  classical
  have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_ne_zero
  simp [uniform, hc]

private theorem uniform_entropy {X : Type*} [Fintype X] [DecidableEq X] (F : Finset X)
    (hn : F.Nonempty) :
    (∑ x, uniform F x * Real.log (uniform F x / ((Fintype.card X : ℝ)⁻¹))) =
      Real.log ((Fintype.card X : ℝ) / F.card) := by
  classical
  have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_ne_zero
  have hval (x : X) : uniform F x * Real.log (uniform F x / ((Fintype.card X : ℝ)⁻¹)) =
      if x ∈ F then (F.card : ℝ)⁻¹ * Real.log ((Fintype.card X : ℝ) / F.card) else 0 := by
    by_cases h : x ∈ F <;> simp [uniform, h, div_eq_mul_inv, mul_comm]
  simp_rw [hval]
  simp [hc]

private theorem uniform_mean {X : Type*} [Fintype X] [DecidableEq X] (F : Finset X)
    (φ : X → ℂ) : CharacterBudget.mean (uniform F) φ = (∑ x ∈ F, φ x) / F.card := by
  classical
  unfold CharacterBudget.mean
  have hval (x : X) : (uniform F x : ℂ) * φ x =
      if x ∈ F then φ x / (F.card : ℂ) else 0 := by
    by_cases h : x ∈ F <;> simp [uniform, h, div_eq_mul_inv, mul_comm]
  simp_rw [hval]
  simp [← Finset.sum_div]

/-- Relative-dissociated frequencies with seed symbol at least η have dimension
at most a constant multiple of the sampling information divided by η. -/
theorem additive_relative_dimension {Γ : Type*} [Fintype Γ]
    (S B : Finset G) (m : ℕ) (hS : S.Nonempty) (hB : B.Nonempty)
    (φ : Γ → G → ℂ) (hφ : ∀ j x, ‖φ j x‖ ≤ 1) {M η : ℝ} (hM : 0 < M)
    (relative : ∀ c : Γ → ℂ, (∀ j, ‖c j‖ ≤ 1) →
      ∑ x : ↥S, (S.card : ℝ)⁻¹ * (∏ j, (1 + (c j * φ j (x:G)).re)) ≤ M)
    (detected : ∀ j, η ≤ seedSymbol S B m (φ j)) :
    (Fintype.card Γ : ℝ) * η ≤ 8 * ((m : ℝ) * Real.log (((B-S).card : ℝ)/B.card) + Real.log M) := by
  classical
  let Z := Fin m → ↥(B-S)
  let F (z : Z) := R3.posteriorSeeds S B m z
  let rows (z : Z) : Finset ↥S := if (F z).Nonempty then F z else univ
  let total : ℝ := (S.card : ℝ) * (B.card : ℝ)^m
  let w (z : Z) : ℝ := ((F z).card : ℝ) / total
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have ht : 0 < total := mul_pos hs (pow_pos hb _)
  have hcount : (∑ z : Z, ((F z).card : ℝ)) = total := by
    simp only [F, R3.posteriorSeeds_card, ← Nat.cast_sum, R3.sum_observationFiber]
    simp [total, Fintype.card_prod]
  have normw : ∑ z, w z = 1 := by simp only [w, ← Finset.sum_div, hcount, div_self ht.ne']
  have hrow (z : Z) : (rows z).Nonempty := by
    dsimp [rows]
    split
    · assumption
    · exact ⟨⟨_,hS.choose_spec⟩, mem_univ _⟩
  have infobound : (∑ z, w z * ∑ x : ↥S, uniform (rows z) x *
      Real.log (uniform (rows z) x / ((S.card:ℝ)⁻¹))) ≤
      (m : ℝ) * Real.log (((B-S).card : ℝ)/B.card) := by
    have eqv (z : Z) : w z * (∑ x : ↥S, uniform (rows z) x *
        Real.log (uniform (rows z) x / ((S.card:ℝ)⁻¹))) =
        (((F z).card : ℝ) * Real.log ((S.card : ℝ)/(F z).card)) / total := by
      by_cases hz : (F z).Nonempty
      · have e := uniform_entropy (F z) hz
        simp only [Fintype.card_coe] at e
        have hr : rows z = F z := by simp [rows, hz]
        rw [hr, e]
        dsimp [w]
        ring
      · have he : F z = ∅ := not_nonempty_iff_eq_empty.mp hz
        simp [w, he]
    simp_rw [eqv]
    rw [← Finset.sum_div]
    exact R3.additive_posterior_entropy S B m hS hB
  have learned (j : Γ) : η ≤ ∑ z, w z *
      ‖CharacterBudget.mean (uniform (rows z)) (fun x : ↥S => φ j (x:G))‖^2 := by
    apply (detected j).trans_eq
    unfold seedSymbol
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro z _
    by_cases hz : (F z).Nonempty
    · have hr : rows z = F z := by simp [rows, hz]
      rw [hr, uniform_mean]
      dsimp [w, F, total]
      ring
    · have he : F z = ∅ := not_nonempty_iff_eq_empty.mp hz
      change ((F z).card : ℝ) * _ / total = w z * _
      simp [w, he]
  apply CharacterBudget.relative_dimension w (fun z => uniform (rows z))
    (fun _ => (S.card : ℝ)⁻¹) (fun j x => φ j (x:G))
    (fun z => div_nonneg (Nat.cast_nonneg _) ht.le) normw
    (fun z x => by unfold uniform; split <;> positivity)
    (fun _ => (inv_pos.mpr hs).le) (fun _ _ _ => inv_pos.mpr hs)
    (fun z => uniform_mass _ (hrow z)) (fun j x => hφ j (x:G)) hM
    relative infobound learned

end R3.SeedSpectrum
