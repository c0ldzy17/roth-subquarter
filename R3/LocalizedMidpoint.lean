import R3.FirstCompanionExtract

/-! Concrete local midpoint deficiency on protected portions of a wide window.
The signal is centered on the window B and the averaging weight is arbitrary. -/

open scoped BigOperators
open Finset R3.Unbalancing R3.RichExtraction R3.LocalMomentTransfer R3.MidpointSeed
namespace R3.LocalizedMidpoint

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- c times (the source indicator minus its relative-density background). -/
noncomputable def localBalanced (A B : Finset G) (x : G) : ℝ :=
  (Real.sqrt B.card/A.card) * (ind A x - (A.card:ℝ)/B.card * ind B x)

private theorem indicator_cap (B : Finset G) (z : G) : conv (ind B) (ind B) z ≤ B.card := by
  rw [← mass_ind B]
  unfold conv
  apply sum_le_sum
  intro x _
  by_cases hx : x ∈ B <;> by_cases hz : z-x ∈ B <;> simp [ind,hx,hz]

private theorem mixed_covered (A B : Finset G) (z : G) (cover : ∀ x ∈ A, z-x ∈ B) :
    conv (ind A) (ind B) z = A.card := by
  rw [← mass_ind A]
  unfold conv
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · simp [ind,hx,cover x hx]
  · simp [ind,hx]

private theorem expand_balanced (A B : Finset G) (z : G) :
    conv (localBalanced A B) (localBalanced A B) z =
      (Real.sqrt B.card/A.card)^2 * (conv (ind A) (ind A) z -
        ((A.card:ℝ)/B.card)*conv (ind A) (ind B) z -
        ((A.card:ℝ)/B.card)*conv (ind B) (ind A) z +
        ((A.card:ℝ)/B.card)^2 * conv (ind B) (ind B) z) := by
  let c : ℝ := Real.sqrt B.card/A.card
  let α : ℝ := (A.card:ℝ)/B.card
  have expand :
      conv (localBalanced A B) (localBalanced A B) z =
        c^2 * (conv (ind A) (ind A) z - α*conv (ind A) (ind B) z -
          α*conv (ind B) (ind A) z + α^2 * conv (ind B) (ind B) z) := by
    simp only [conv, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro x _
    change (c*(ind A x-α*ind B x))*(c*(ind A (z-x)-α*ind B (z-x))) = _
    ring
  exact expand

/-- A progression-free midpoint covered by the wide window. The only arithmetic
restriction needed is that the reflections of source points lie in B. -/
theorem hole_at {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ThreeAPFree (A : Set G)) (large : 2*(B.card:ℝ) ≤ (A.card:ℝ)^2)
    {a : G} (ha : a ∈ A) (cover : ∀ x ∈ A, a+a-x ∈ B) :
    conv (localBalanced A B) (localBalanced A B) (a+a) ≤ -(1/2:ℝ) := by
  let c : ℝ := Real.sqrt B.card/A.card
  let α : ℝ := (A.card:ℝ)/B.card
  let z := a+a
  have hi : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hw : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have expand := expand_balanced A B z
  have ba : conv (ind B) (ind A) z = A.card := by
    rw [conv_comm (ind B) (ind A)]
    exact mixed_covered A B z cover
  have cmp := mul_le_mul_of_nonneg_left (indicator_cap B z) (sq_nonneg α)
  have eq' : c^2 * (1 - α*(A.card:ℝ) - α*(A.card:ℝ) + α^2*(B.card:ℝ)) =
      (B.card:ℝ)/(A.card:ℝ)^2-1 := by
    dsimp [c,α]
    rw [div_pow,Real.sq_sqrt hw.le]
    field_simp
    ring
  rw [expand, midpoint_count hf ha, mixed_covered A B z cover, ba]
  change c^2*(1-α*A.card-α*A.card+α^2*conv (ind B) (ind B) z) ≤ _
  calc
    _ ≤ c^2*(1-α*A.card-α*A.card+α^2*B.card) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
    _ = _ := eq'
    _ ≤ _ := by
      have e : (B.card:ℝ)/(A.card:ℝ)^2 ≤ 1/2 :=
        (div_le_iff₀ (sq_pos_of_pos hi)).mpr (by linarith)
      linarith

omit [DecidableEq G] in
/-- Transfer the total mass of a collection of covered midpoint holes to
an even moment under the actual local difference weight. -/
theorem weighted_holes {D : Finset G} {h f : G → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hole : ∀ z ∈ D, conv f f z ≤ -(1/2:ℝ)) (m : ℕ) :
    (∑ z ∈ D, conv h h z) * (1/2:ℝ)^(2*m) ≤
      ∑ z, autocorr h z * (autocorr f z)^(2*m) := by
  have ev := even_two_mul m
  have nonneg (z : G) : 0 ≤ conv h h z := sum_nonneg (fun x _ => mul_nonneg (hh x) (hh _))
  calc
    _ = ∑ z ∈ D, conv h h z * (1/2:ℝ)^(2*m) := Finset.sum_mul ..
    _ ≤ ∑ z ∈ D, conv h h z * (conv f f z)^(2*m) := by
      apply sum_le_sum
      intro z hz
      apply mul_le_mul_of_nonneg_left _ (nonneg z)
      rw [← ev.pow_abs (conv f f z)]
      apply pow_le_pow_left₀ (by norm_num)
      have e := hole z hz
      rw [abs_of_nonpos (by linarith : conv f f z ≤ 0)]
      linarith
    _ ≤ ∑ z, conv h h z * (conv f f z)^(2*m) :=
      Finset.sum_le_univ_sum_of_nonneg (fun z => mul_nonneg (nonneg z) (ev.pow_nonneg _))
    _ ≤ _ := self_moment_le h f _

/-- A local signed seed of explicitly controlled order from an actual
progression-free set. Its remaining input is the reflected-window coverage
and total h*h mass of the chosen midpoints. -/
theorem localized_seed {A B T : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ThreeAPFree (A : Set G)) (large : 2*(B.card:ℝ) ≤ (A.card:ℝ)^2)
    (hT : T ⊆ A) (cover : ∀ a ∈ T, ∀ x ∈ A, a+a-x ∈ B)
    (h : G → ℝ) (hh : ∀ x, 0 ≤ h x) (m : ℕ) :
    (∑ z ∈ doubles T, conv h h z) * (1/2:ℝ)^(2*m) ≤
      ∑ z, autocorr h z * (autocorr (localBalanced A B) z)^(2*m) := by
  apply weighted_holes hh _ m
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  exact hole_at hA hB hf large (hT ha) (cover _ ha)

/-- Robust local midpoint deficit. Seven eighths of the source may be covered
by the reflected window when the square of its size is at least four window volumes. -/
theorem hole_of_overlap {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ThreeAPFree (A : Set G)) (large : 4*(B.card:ℝ) ≤ (A.card:ℝ)^2)
    {a : G} (ha : a ∈ A)
    (overlap : (7/8:ℝ)*A.card ≤ conv (ind A) (ind B) (a+a)) :
    conv (localBalanced A B) (localBalanced A B) (a+a) ≤ -(1/2:ℝ) := by
  let z := a+a
  let c : ℝ := Real.sqrt B.card/A.card
  let α : ℝ := (A.card:ℝ)/B.card
  have hi : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hw : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have αpos : 0 ≤ α := div_nonneg hi.le hw.le
  have corr := mul_le_mul_of_nonneg_left overlap αpos
  have cap := mul_le_mul_of_nonneg_left (indicator_cap B z) (sq_nonneg α)
  rw [expand_balanced,midpoint_count hf ha]
  change c^2*(1-α*conv (ind A) (ind B) z-α*conv (ind B) (ind A) z+
    α^2*conv (ind B) (ind B) z) ≤ _
  rw [conv_comm (ind B) (ind A)]
  calc
    _ ≤ c^2*(1-2*(α*((7/8:ℝ)*A.card))+α^2*B.card) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      change α*((7/8:ℝ)*A.card) ≤ α*conv (ind A) (ind B) z at corr
      linarith
    _ = (B.card:ℝ)/(A.card:ℝ)^2-3/4 := by
      dsimp [c,α]
      rw [div_pow,Real.sq_sqrt hw.le]
      field_simp
      ring
    _ ≤ _ := by
      have e : (B.card:ℝ)/(A.card:ℝ)^2 ≤ 1/4 :=
        (div_le_iff₀ (sq_pos_of_pos hi)).mpr (by linarith)
      linarith


/-- Approximate reflected coverage suffices on every chosen midpoint. -/
theorem robust_seed {A B T : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ThreeAPFree (A : Set G)) (large : 4*(B.card:ℝ) ≤ (A.card:ℝ)^2)
    (hT : T ⊆ A) (cover : ∀ a ∈ T, (7/8:ℝ)*A.card ≤ conv (ind A) (ind B) (a+a))
    (h : G → ℝ) (hh : ∀ x, 0 ≤ h x) (m : ℕ) :
    (∑ z ∈ doubles T, conv h h z) * (1/2:ℝ)^(2*m) ≤
      ∑ z, autocorr h z * (autocorr (localBalanced A B) z)^(2*m) := by
  apply weighted_holes hh _ m
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  exact hole_of_overlap hA hB hf large (hT ha) (cover _ ha)

end R3.LocalizedMidpoint
