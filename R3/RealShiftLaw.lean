import R3.WeightedPosterior
import R3.EntropyConvolution
import R3.ShiftLaw
import R3.MarkedPosterior

/-! Weighted additive posterior transitions and their physical displacement law. -/

open Finset Matrix
open scoped BigOperators Pointwise
namespace R3.RealShiftLaw
open AdaptiveEntropy
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

structure Law (G : Type*) [Fintype G] where
  val : G → ℝ
  nonneg : ∀ x, 0 ≤ val x
  total : ∑ x, val x = 1

noncomputable def uniform (S : Finset G) (hS : S.Nonempty) : Law G where
  val := Bohr.uniform S
  nonneg := EntropyLevel.uniform_nonneg S
  total := Bohr.uniform_mass S hS

noncomputable def Law.smooth (p k : Law G) : Law G :=
  ⟨convMass p.val k.val, conv_nonneg _ _ p.nonneg k.nonneg, conv_normalized _ _ p.total k.total⟩

noncomputable def likelihood (a p : Law G) (m : ℕ) :=
  tupleLikelihood (fun i s => a.val (s-i)) (fun i y => p.val (y-i)) m

noncomputable def transition (a p : Law G) (m : ℕ) : Matrix G G ℝ :=
  Reversible.step (jointEdge (likelihood a p m))

theorem likelihood_nonneg (a p : Law G) (m) (i z) : 0 ≤ likelihood a p m i z :=
  mul_nonneg (a.nonneg _) (prod_nonneg fun _ _ => p.nonneg _)

theorem shift_sum (f : G → ℝ) (i : G) : (∑ x, f (x-i)) = ∑ x, f x := by
  simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-i)) f

theorem transition_rows (a p : Law G) (m i) : ∑ j, transition a p m i j = 1 := by
  unfold transition Reversible.step
  rw [sum_comm]
  simp_rw [edge_sum _ (likelihood_nonneg a p m)]
  unfold likelihood tupleLikelihood
  rw [Fintype.sum_prod_type]
  have hs : (∑ f : Fin m → G, ∏ j, p.val (f j-i)) = 1 := by
    rw [←Fintype.sum_pow (fun y => p.val (y-i)), shift_sum, p.total, one_pow]
  simp_rw [←mul_sum, hs, mul_one, shift_sum, a.total]

theorem transition_nonneg (a p : Law G) (m i j) : 0 ≤ transition a p m i j :=
  sum_nonneg fun z _ => div_nonneg (mul_nonneg (likelihood_nonneg a p m i z)
    (likelihood_nonneg a p m j z)) (sum_nonneg fun x _ => likelihood_nonneg a p m x z)

theorem translated_likelihood (a p : Law G) (m) (i g : G) (z) :
    likelihood a p m (i+g) (ShiftLaw.markShift m g z) = likelihood a p m i z := by
  change a.val ((z.1+g)-(i+g)) * (∏ t, p.val ((z.2 t+g)-(i+g))) = _
  simp only [add_sub_add_right_eq_sub]
  rfl

theorem translated_edge (a p : Law G) (m) (i j g : G) (z) :
    jointEdge (likelihood a p m) (i+g) (j+g) (ShiftLaw.markShift m g z) =
      jointEdge (likelihood a p m) i j z := by
  unfold jointEdge
  rw [translated_likelihood, translated_likelihood]
  rw [←Equiv.sum_comp (Equiv.addRight g)
    (fun y => likelihood a p m y (ShiftLaw.markShift m g z))]
  simp only [Equiv.coe_addRight, translated_likelihood]

theorem translated_transition (a p : Law G) (m) (i j g : G) :
    transition a p m (i+g) (j+g) = transition a p m i j := by
  unfold transition Reversible.step
  rw [←Equiv.sum_comp (ShiftLaw.markShift m g)
    (fun z => jointEdge (likelihood a p m) (i+g) (j+g) z)]
  simp only [translated_edge]

noncomputable def displacement (a p : Law G) (m : ℕ) : Law G :=
  ⟨transition a p m 0, transition_nonneg a p m 0, transition_rows a p m 0⟩

theorem is_shift (a p : Law G) (m i j) :
    transition a p m i j = (displacement a p m).val (j-i) := by
  simpa [displacement] using translated_transition a p m 0 (j-i) i

theorem symmetric (a p : Law G) (m) (d : G) :
    (displacement a p m).val (-d) = (displacement a p m).val d := by
  have h : transition a p m d 0 = transition a p m 0 d := by
    unfold transition Reversible.step
    apply sum_congr rfl
    intro z _
    simp only [jointEdge, mul_comm (likelihood a p m d z)]
  simpa only [is_shift, zero_sub, sub_zero] using h

def Supported (p : Law G) (T : Finset G) : Prop := ∀ x, p.val x ≠ 0 → x ∈ T

theorem uniform_supported (S : Finset G) (hS) : Supported (uniform S hS) S := by
  intro x hx
  by_contra hn
  simp [uniform, Bohr.uniform, hn] at hx

theorem displacement_supported (a p : Law G) (m) (S : Finset G) (hs : Supported a S) :
    Supported (displacement a p m) (S-S) := by
  intro d hd
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hd
  change likelihood a p m 0 z * likelihood a p m d z / _ ≠ 0 at hz
  have hn := (div_ne_zero_iff.mp hz).1
  have h0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn :
    likelihood a p m 0 z ≠ 0)
  have h1 := left_ne_zero_of_mul (right_ne_zero_of_mul hn :
    likelihood a p m d z ≠ 0)
  have h := Finset.sub_mem_sub (hs _ h0) (hs _ h1)
  simpa using h

theorem smooth_supported (p k : Law G) (A B : Finset G) (hp : Supported p A)
    (hk : Supported k B) : Supported (p.smooth k) (A+B) := by
  intro x hx
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero hx
  simpa using add_mem_add (hp _ (right_ne_zero_of_mul ht)) (hk _ (left_ne_zero_of_mul ht))

theorem advance (a p q : Law G) (m j) :
    (∑ i, q.val i * transition a p m i j) = (q.smooth (displacement a p m)).val j := by
  change _ = ∑ d, _ * q.val (j-d)
  simp_rw [is_shift]
  let e : Equiv.Perm G := (Equiv.neg G).trans (Equiv.addRight j)
  rw [←Equiv.sum_comp e (fun d => (displacement a p m).val d * q.val (j-d))]
  apply sum_congr rfl
  intro i _
  change _ = (displacement a p m).val (-i+j) * q.val (j-(-i+j))
  rw [show -i+j = j-i by abel, sub_sub_cancel, mul_comm]

end R3.RealShiftLaw
