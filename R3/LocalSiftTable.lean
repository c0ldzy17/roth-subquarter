import R3.FirstCompanionExtract

/-! A first-sift tuple table with both endpoints restricted to the same
finite sampling chart. The shifts still range over the ambient group. -/

open scoped BigOperators
open Finset R3.MidpointSeed R3.Unbalancing R3.FirstCompanionExtract R3.RichExtraction

namespace R3.LocalSiftTable
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def fiber (A C : Finset G) {p : ℕ} (v : Fin p → G) : Finset G := C ∩ common A v

theorem fiber_subset (A C : Finset G) {p : ℕ} (v : Fin p → G) : fiber A C v ⊆ C :=
  inter_subset_left

noncomputable def signal (W : ℝ) (A : Finset G) (d : G) :=
  W/(A.card:ℝ)^2 * autocorr (ind A) d

theorem signal_nonneg {W : ℝ} (hW : 0≤W) (A : Finset G) (d : G) : 0≤signal W A d := by
  apply mul_nonneg (div_nonneg hW (sq_nonneg _))
  apply sum_nonneg
  intro x _
  by_cases hx : x∈A <;> by_cases hy : x-d∈A <;> simp [ind,hx,hy]

theorem signal_cap {W : ℝ} (hW : 0≤W) {A : Finset G} (hA : A.Nonempty) (d : G) :
    signal W A d ≤ W/A.card := by
  have h : autocorr (ind A) d ≤ A.card := by
    rw [←mass_ind A]
    apply sum_le_sum
    intro x _
    by_cases hx : x∈A <;> by_cases hy : x-d∈A <;> simp [ind,hx,hy]
  have ha : 0<(A.card:ℝ) := by exact_mod_cast hA.card_pos
  calc
    _ ≤ W/(A.card:ℝ)^2*A.card := mul_le_mul_of_nonneg_left h (div_nonneg hW (sq_nonneg _))
    _ = _ := by field_simp

omit [DecidableEq G] in
theorem corr_pair (h F : G → ℝ) :
    (∑ d,autocorr h d * F d) = ∑ x,∑ y,h x*h y*F (x-y) := by
  unfold autocorr
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simpa using Equiv.sum_comp (Equiv.subLeft x) (fun y => h x*h y*F (x-y))

omit [Fintype G] [AddCommGroup G] in
theorem law_nonneg (C : Finset G) (x : G) : 0≤law C x := by
  unfold law
  apply div_nonneg _ (Nat.cast_nonneg _)
  by_cases h : x∈C <;> simp [ind,h]

omit [AddCommGroup G] in
theorem law_mass {C : Finset G} (hC : C.Nonempty) : ∑ x,law C x=1 := by
  have hc : (C.card:ℝ)≠0 := by exact_mod_cast hC.card_ne_zero
  simp only [law,←sum_div,mass_ind,div_self hc]

theorem weight_nonneg (C : Finset G) (d : G) : 0≤autocorr (law C) d :=
  sum_nonneg (fun x _ => mul_nonneg (law_nonneg C x) (law_nonneg C _))

theorem weight_mass {C : Finset G} (hC : C.Nonempty) : ∑ d,autocorr (law C) d=1 := by
  have h := corr_pair (law C) (fun _ => 1)
  simpa only [mul_one,←mul_sum,law_mass hC,←sum_mul] using h

theorem fiber_mass_sum (A C : Finset G) (p : ℕ) :
    (∑ v : Fin p → G,((fiber A C v).card:ℝ)) = (C.card:ℝ)*(A.card:ℝ)^p := by
  classical
  have ht := R3.ProductSift.all_fibers p (fun (x : C) (s : G) => ind A (x.val+s))
  have row (v : Fin p → G) :
      (∑ x : C,R3.ProductSift.fiber (fun (x : C) (s : G) => ind A (x.val+s)) v x) =
      (fiber A C v).card := by
    simp only [R3.ProductSift.fiber,←common_ind]
    change (∑ x∈C.attach,ind (common A v) x.val) = _
    rw [sum_attach C (ind (common A v))]
    simp [ind,fiber]
  have shift (x : C) : ∑ s,ind A (x.val+s)=A.card :=
    (Equiv.sum_comp (Equiv.addLeft x.val) (ind A)).trans (mass_ind A)
  simpa only [row,shift,Finset.sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using ht

theorem score_table (A C : Finset G) (p : ℕ) (F : G → ℝ) :
    (∑ v : Fin p → G,rawScore (fiber A C v) F) =
      ∑ x∈C,∑ y∈C,(autocorr (ind A) (x-y))^p*F (x-y) := by
  classical
  let a := fun (x s : G) => ind A (x+s)
  have H := R3.Sifting.tuple_tilt p a a (fun x y => ind C x * ind C y * F (x-y))
  have row (v : Fin p → G) :
      (∑ x,∑ y,ind C x*ind C y*F (x-y)*(∏ i,a x (v i))*(∏ i,a y (v i))) =
        rawScore (fiber A C v) F := by
    change (∑ x,∑ y,ind C x*ind C y*F (x-y)*(∏ i,ind A (x+v i))*(∏ i,ind A (y+v i)))=_
    simp_rw [←common_ind]
    simp [rawScore,fiber,ind,mul_ite,ite_mul,Finset.sum_ite_irrel,Finset.inter_comm]
  have fac (x y : G) : (∑ s,a x s*a y s)=autocorr (ind A) (x-y) := (corr_as_gram (ind A) x y).symm
  simp_rw [row,fac] at H
  rw [H]
  simp [ind,ite_mul,Finset.sum_ite_irrel,mul_comm]

theorem normalized_score (W : ℝ) (A C : Finset G) (p : ℕ) (F : G → ℝ) :
    ((W/(A.card:ℝ)^2)^p/(C.card:ℝ)^2)*(∑ v : Fin p → G,rawScore (fiber A C v) F) =
    ∑ d,autocorr (law C) d * ((signal W A d)^p*F d) := by
  classical
  rw [score_table,corr_pair]
  simp only [signal,mul_pow,law]
  have term (x y : G) :
      ind C x/C.card*(ind C y/C.card)*((W/(A.card:ℝ)^2)^p*(autocorr (ind A) (x-y))^p*F (x-y)) =
      ind C x*(ind C y*(((W/(A.card:ℝ)^2)^p/(C.card:ℝ)^2)*((autocorr (ind A) (x-y))^p*F (x-y)))) := by ring
  simp_rw [term]
  simp [ind,ite_mul,Finset.sum_ite_irrel,Finset.mul_sum]

end R3.LocalSiftTable
