import R3.TupleSelection

/-! A mixed tuple is selected from two actual independent window fibers. -/

open scoped BigOperators
namespace R3.ProductSift
open R3.TupleSelection
variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]

def fiber {p : ℕ} (a : X → S → ℝ) (t : Fin p → S) (x : X) : ℝ :=
  ∏ j, a x (t j)

def weight {p : ℕ} (a : X → S → ℝ) (b : Y → S → ℝ) (t : Fin p → S) (z : X × Y) : ℝ :=
  fiber a t z.1 * fiber b t z.2

def pairValue (a : X → S → ℝ) (b : Y → S → ℝ) (z : X × Y) : ℝ :=
  ∑ s, a z.1 s * b z.2 s

def partition (a : X → S → ℝ) (b : Y → S → ℝ) (p : ℕ) : ℝ :=
  ∑ z : X × Y, (pairValue a b z)^p

omit [Fintype X] [Fintype S] in
theorem fiber_nonneg {p : ℕ} {a : X → S → ℝ} (ha : ∀ x s, 0 ≤ a x s)
    (t : Fin p → S) (x : X) : 0 ≤ fiber a t x :=
  Finset.prod_nonneg (fun i _ => ha x (t i))

omit [Fintype S] in
theorem factor_row (a : X → S → ℝ) (b : Y → S → ℝ) {p : ℕ} (t : Fin p → S) :
    rowMass (weight a b) t = (∑ x, fiber a t x)*(∑ y, fiber b t y) := by
  simp only [rowMass, weight, Fintype.sum_prod_type, ← Finset.mul_sum, Finset.sum_mul]

theorem integrate_tuple (a : X → S → ℝ) (b : Y → S → ℝ) (p : ℕ) (v : X × Y → ℝ) :
    (∑ t : Fin p → S, ∑ z, weight a b t z * v z) =
    ∑ z, (pairValue a b z)^p * v z := by
  have h := R3.Sifting.tuple_tilt p a b (fun x y => v (x,y))
  simpa only [weight, fiber, pairValue, Fintype.sum_prod_type, mul_comm _ (v _),
    mul_assoc] using h

theorem all_mass (a : X → S → ℝ) (b : Y → S → ℝ) (p : ℕ) :
    (∑ t : Fin p → S, rowMass (weight a b) t) = partition a b p := by
  simpa [rowMass, partition] using integrate_tuple a b p (fun _ => 1)

theorem higher (a : X → S → ℝ) (b : Y → S → ℝ) (p j : ℕ) :
    (∑ t : Fin p → S, ∑ z, weight a b t z*(pairValue a b z)^j) = partition a b (p+j) := by
  simpa only [partition, pow_add] using integrate_tuple a b p (fun z => (pairValue a b z)^j)

theorem reciprocal_cost {p : ℕ} {a : X → S → ℝ} {b : Y → S → ℝ}
    (hb : ∀ y s, 0 ≤ b y s) :
    (∑ t : Fin p → S, rowMass (weight a b) t*(∑ x, fiber a t x)⁻¹) ≤
      ∑ t : Fin p → S, ∑ y, fiber b t y := by
  apply Finset.sum_le_sum
  intro t _
  rw [factor_row]
  by_cases hz : ∑ x, fiber a t x = 0
  · simpa only [hz, zero_mul] using Finset.sum_nonneg (fun y _ => fiber_nonneg hb t y)
  · apply le_of_eq
    field_simp

theorem reciprocal_cost_right {p : ℕ} {a : X → S → ℝ} {b : Y → S → ℝ}
    (ha : ∀ x s, 0 ≤ a x s) :
    (∑ t : Fin p → S, rowMass (weight a b) t*(∑ y, fiber b t y)⁻¹) ≤
      ∑ t : Fin p → S, ∑ x, fiber a t x := by
  apply Finset.sum_le_sum
  intro t _
  rw [factor_row]
  by_cases hz : ∑ y, fiber b t y = 0
  · simpa only [hz, mul_zero, zero_mul] using Finset.sum_nonneg (fun x _ => fiber_nonneg ha t x)
  · apply le_of_eq
    field_simp

theorem all_fibers (p : ℕ) (a : X → S → ℝ) :
    (∑ t : Fin p → S, ∑ x, fiber a t x) = ∑ x, (∑ s, a x s)^p := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold fiber
  rw [← Fintype.prod_sum (fun (_ : Fin p) (s : S) => a x s)]
  simp

omit [Fintype S] in
theorem conditional_product {p : ℕ} (a : X → S → ℝ) (b : Y → S → ℝ)
    (t : Fin p → S) (v : X × Y → ℝ) :
    rowMean (weight a b) v t = ∑ x, ∑ y,
      (fiber a t x/(∑ i, fiber a t i))*(fiber b t y/(∑ j, fiber b t j))*v (x,y) := by
  unfold rowMean
  rw [factor_row, Fintype.sum_prod_type]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [weight, div_eq_mul_inv, mul_inv_rev]
  ring

/-- A positive-mass tuple, its slope and the two reciprocal sizes. The cost
numerators are exact powers of the original one-emission row totals. -/
theorem select_tuple (a : X → S → ℝ) (b : Y → S → ℝ) (ha : ∀ x s, 0 ≤ a x s)
    (hb : ∀ y s, 0 ≤ b y s) (p : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (hW : 0 < partition a b p) (hM : 0 < partition a b (p+1))
    (hS : 0 < partition a b (p+2)) (hA : 0 < ∑ x, (∑ s, a x s)^p)
    (hB : 0 < ∑ y, (∑ s, b y s)^p) :
    ∃ t : Fin p → S, 0 < rowMass (weight a b) t ∧
      (1-ε)*(partition a b (p+1)/partition a b p) ≤
        rowMean (weight a b) (pairValue a b) t ∧
      (∑ x, fiber a t x)⁻¹ ≤
        4*partition a b (p+2)*(∑ y, (∑ s, b y s)^p)/((partition a b (p+1))^2*ε^2) ∧
      (∑ y, fiber b t y)⁻¹ ≤
        4*partition a b (p+2)*(∑ x, (∑ s, a x s)^p)/((partition a b (p+1))^2*ε^2) := by
  apply R3.TupleSelection.select (a := weight a b)
    (fun t z => mul_nonneg (fiber_nonneg ha t z.1) (fiber_nonneg hb t z.2))
    (pairValue a b) _ _
    (fun t => inv_nonneg.mpr (Finset.sum_nonneg (fun x _ => fiber_nonneg ha t x)))
    (fun t => inv_nonneg.mpr (Finset.sum_nonneg (fun y _ => fiber_nonneg hb t y)))
    hW hM hS hB hA he he' (all_mass a b p)
  · simpa using higher a b p 1
  · exact (higher a b p 2).le
  · simpa only [all_fibers] using reciprocal_cost (a := a) (p := p) hb
  · simpa only [all_fibers] using reciprocal_cost_right (b := b) (p := p) ha

end R3.ProductSift
