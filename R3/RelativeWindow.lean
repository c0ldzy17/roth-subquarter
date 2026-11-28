import R3.PhaseFrame

/-! # From relative spectral dimension to a physical Bohr frame

A smoothed broad window dominates the uniform anchor on the anchor itself.
This supplies a Riesz-product bound for every separated small subfamily of
the detected spectrum. A cardinality truncation gives the size of a maximal
separated family without assuming a bound on the full spectrum.
-/
open Finset
namespace R3.PhaseFrame
open PhysicalChart (Frame)
variable {n : ℕ} [NeZero n]

noncomputable def halfBand (T : Finset (ZMod n)) : Set (Char n) :=
  {χ | 1/2 ≤ ‖Bohr.coeff (Bohr.uniform T) χ‖}

theorem halfBand_zero (T : Finset (ZMod n)) (ht : T.Nonempty) : 0 ∈ halfBand T := by
  change 1/2 ≤ ‖Bohr.coeff (Bohr.uniform T) 0‖
  rw [Bohr.coeff_zero, Bohr.uniform_mass T ht]
  norm_num

theorem halfBand_neg (T : Finset (ZMod n)) {χ : Char n} (h : χ ∈ halfBand T) :
    -χ ∈ halfBand T := by
  have eq : Bohr.coeff (Bohr.uniform T) (-χ) =
      (starRingEnd ℂ) (Bohr.coeff (Bohr.uniform T) χ) := by
    unfold Bohr.coeff
    simp only [map_sum,map_mul,AddChar.neg_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,Complex.conj_ofReal]
  change 1/2 ≤ ‖Bohr.coeff (Bohr.uniform T) (-χ)‖
  rwa [eq,Complex.norm_conj]

/-- Relative dissociation condition used by the finite posterior dimension
theorem. It is measured on the genuine unsmoothed anchor S. -/
noncomputable def rieszBound (S : Finset (ZMod n)) (F : Finset (Char n)) : Prop :=
  ∀ c : (↥F) → ℂ, (∀ χ, ‖c χ‖ ≤ 1) →
    (∑ x : ↥S, (S.card:ℝ)⁻¹ * ∏ χ : ↥F, (1 + (c χ * (χ.val (x:ZMod n):ℂ)).re)) ≤ 4

/-- Domination of the anchor by the smoothed outer window turns Fourier
decay before the Riesz expansion into the required original-anchor budget. -/
theorem anchor_riesz (S T U : Finset (ZMod n)) (ht : T.Nonempty) (hu : U.Nonempty)
    (j : ℕ) (flat : ∀ x ∈ S, (S.card:ℝ)⁻¹ ≤ 2*Bohr.smoothIter T j (Bohr.uniform U) x)
    (F : Finset (Char n)) (size : F.card ≤ j) (sep : Bohr.separated (halfBand T) F) :
    rieszBound S F := by
  classical
  intro c hc
  let c' := fun χ => if h : χ ∈ F then c ⟨χ,h⟩ else 0
  have hc' χ : ‖c' χ‖ ≤ 1 := by
    by_cases h : χ ∈ F <;> simp [c',h,hc]
  let p := Bohr.smoothIter T j (Bohr.uniform U)
  let w := fun x : ZMod n => ∏ χ ∈ F, (1+(c' χ*(χ x:ℂ)).re)
  have prod_eq x : (∏ χ : ↥F, (1+(c χ*(χ.val x:ℂ)).re)) = w x := by
    dsimp [w]
    rw [←prod_coe_sort F (fun χ => 1+(c' χ*(χ x:ℂ)).re)]
    apply prod_congr rfl
    intro χ _
    simp [c',χ.property]
  have non (x) : 0 ≤ w x := by
    apply prod_nonneg
    intro χ _
    have lb := (abs_le.mp (Complex.abs_re_le_norm (c' χ * (χ x:ℂ)))).1
    rw [norm_mul,Circle.norm_coe,mul_one] at lb
    linarith [hc' χ]
  have pn x : 0 ≤ p x := Bohr.smoothIter_nonnegative T (Bohr.uniform U)
    (EntropyLevel.uniform_nonneg U) j x
  have r := Bohr.half_spectrum_riesz T U ht hu j c' hc' F sep
  have power : (2:ℝ)^F.card ≤ 2^j := pow_le_pow_right₀ (by norm_num) size
  have bounds : ((2:ℝ)^F.card-1)*(1/2)^j ≤ 1 := by
    rw [one_div,inv_pow,←div_eq_mul_inv,div_le_one (by positivity)]
    linarith
  have normR : ‖Bohr.rieszMean p c' 0 F‖ ≤ 2 := by
    have h := norm_add_le (Bohr.rieszMean p c' 0 F-1) 1
    rw [sub_add_cancel,norm_one] at h
    change ‖Bohr.rieszMean p c' 0 F-1‖ ≤ _ at r
    linarith
  have rwR : Bohr.rieszMean p c' 0 F = ((∑ x, p x * w x : ℝ):ℂ) := by
    simp [Bohr.rieszMean,w,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
  have ave : (∑ x, p x * w x) ≤ 2 := by
    rw [rwR,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg
      (fun x _ => mul_nonneg (pn x) (non x)))] at normR
    exact normR
  simp_rw [prod_eq]
  rw [sum_coe_sort S (fun x => (S.card:ℝ)⁻¹*w x)]
  have a := sum_le_sum (s := S) (fun x hx => mul_le_mul_of_nonneg_right (flat x hx) (non x))
  have b := sum_le_sum_of_subset_of_nonneg (f := fun x => p x*w x) (subset_univ S)
    (fun x _ _ => mul_nonneg (pn x) (non x))
  have aux : (∑ x ∈ S, (2*p x)*w x) = 2*(∑ x ∈ S,p x*w x) := by
    rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  change (∑ x ∈ S, (S.card:ℝ)⁻¹*w x) ≤ ∑ x ∈ S,(2*p x)*w x at a
  linarith

/-- A dimension bound for those families passing the Riesz test yields an
actual small family spanning every detected character. -/
theorem short_span (S T U : Finset (ZMod n)) (ht : T.Nonempty) (hu : U.Nonempty)
    (R : ℕ) (Δ : Finset (Char n))
    (flat : ∀ x ∈ S, (S.card:ℝ)⁻¹ ≤ 2*Bohr.smoothIter T (R+1) (Bohr.uniform U) x)
    (dim : ∀ F ⊆ Δ, rieszBound S F → F.card ≤ R) :
    ∃ F ⊆ Δ, F.card ≤ R ∧ ∀ χ ∈ Δ, Bohr.nearSpan (halfBand T) F χ := by
  classical
  obtain ⟨F,hF,sep,covers⟩ := Bohr.exists_separated_spanning (halfBand T)
    (halfBand_zero T ht) (fun _ h => halfBand_neg T h) Δ
  refine ⟨F,hF,?_,covers⟩
  by_contra! bad
  obtain ⟨P,hP,size⟩ := exists_subset_card_eq (s := F) (show R+1 ≤ F.card by omega)
  have psep : Bohr.separated (halfBand T) P :=
    fun V hV W hW => sep V (hV.trans hP) W (hW.trans hP)
  have small := dim P (hP.trans hF) (anchor_riesz S T U ht hu (R+1) flat P size.le psep)
  omega

end R3.PhaseFrame
