import R3.PhysicalInformation
import R3.CharacterBudget
import R3.BohrSmoothing

/-! The large spectrum of the physical displacement is priced by the information of the same experiment. -/
open Finset
open scoped BigOperators ComplexConjugate
namespace R3.RealShiftLaw
open AdaptiveEntropy CharacterBudget
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private theorem char_pair (p : G → ℝ) (χ : AddChar G Circle) :
    (∑ d, (∑ y, (p y:ℂ)*p (d+y)) * (χ d:ℂ)) =
      ((‖mean p (fun x => (χ x:ℂ))‖^2 : ℝ):ℂ) := by
  rw [Complex.sq_norm, ←Complex.mul_conj]
  unfold mean
  simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul]
  conv_lhs => rw [sum_comm]
  conv_rhs => simp only [mul_sum]; rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [←Equiv.sum_comp (Equiv.addRight y)
    (fun t => ((p t:ℂ)*(χ t:ℂ))*((p y:ℂ)*conj (χ y:ℂ)))]
  apply sum_congr rfl
  intro d _
  simp only [Equiv.coe_addRight, χ.map_add_eq_mul, Circle.coe_mul]
  have unit : (χ y:ℂ)*conj (χ y:ℂ) = 1 := by
    rw [Complex.mul_conj, ←Complex.sq_norm, Circle.norm_coe]
    norm_num
  linear_combination -(p y:ℂ)*(p (d+y):ℂ)*(χ d:ℂ)*unit

theorem coeff_gram (a p : Law G) (m : ℕ) (χ : AddChar G Circle) :
    Bohr.coeff (displacement a p m).val χ =
      ((∑ z, (relativeObs a p m).val z *
        ‖mean (relativePost a p m z).val (fun x => (χ x:ℂ))‖^2:ℝ):ℂ) := by
  unfold Bohr.coeff
  simp_rw [physical_posterior, posteriorDisplacement]
  push_cast
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←mul_sum]
  congr 1
  simpa only [sum_mul, mul_assoc, Complex.ofReal_pow] using char_pair (relativePost a p m z).val χ

theorem physical_dimension {Γ : Type*} [Fintype Γ] (a p : Law G) (m : ℕ)
    (χ : Γ → AddChar G Circle) {C η : ℝ} (hC : 0<C)
    (hR : ∀ c : Γ→ℂ, (∀ i, ‖c i‖≤1) →
      ∑ x, (reflected a).val x * ∏ i, (1+(c i*(χ i x:ℂ)).re) ≤ C)
    (hb : ∀ i, η ≤ ‖Bohr.coeff (displacement a p m).val (χ i)‖) :
    (Fintype.card Γ:ℝ)*η ≤ 8*(relativeInfo a p m+Real.log C) := by
  let w := relativeObs a p m
  let f := relativePost a p m
  apply relative_dimension w.val (fun z => (f z).val) (reflected a).val
    (fun j x => (χ j x:ℂ)) w.nonneg w.total (fun z => (f z).nonneg) (reflected a).nonneg
    (posterior_ac (reflected a) (noisyBatch p m)) (fun z => (f z).total)
    (fun j x => (Circle.norm_coe _).le) hC hR le_rfl
  intro j
  have h := hb j
  rw [coeff_gram, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun z _ => mul_nonneg (w.nonneg z) (sq_nonneg _)))] at h
  exact h

end R3.RealShiftLaw
