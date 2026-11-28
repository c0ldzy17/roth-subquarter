import R3.Empirical
import R3.Sampling
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # The additive posterior chain on a finite abelian group -/

open Finset Matrix
open scoped BigOperators Pointwise

namespace R3.AdditivePath

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The group element at the anchored observation and its m independent emissions. -/
def bundle (S B : Finset G) (m : ℕ) (i : G) (x : ↥S × (Fin m → ↥B)) :
    G × (Fin m → G) := (i + x.1, fun l => i + x.2 l)

/-- The mean signal at a state. -/
noncomputable def signal (B : Finset G) (v : G → ℝ) (i : G) : ℝ :=
  (∑ b : ↥B, v (i+b)) / B.card

/-- Empirical signal recorded from the same mark in both directions. -/
noncomputable def mark (m : ℕ) (v : G → ℝ) (z : G × (Fin m → G)) : ℝ :=
  (∑ l, v (z.2 l)) / m

/-- The posterior sampling transition on positions in the group. -/
noncomputable def kernel (S B : Finset G) (m : ℕ) : Matrix G G ℝ :=
  Reversible.step (Sampling.weight (bundle S B m))

private theorem product_mean {A H : Type*} [Fintype A] [Fintype H] [Nonempty A]
    (f : H → ℝ) : (∑ x : A × H, f x.2) / Fintype.card (A × H) =
    (∑ h, f h) / Fintype.card H := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  field_simp

omit [Fintype G] in
/-- Uniform f-values on genuine independent samples from the emitting set;
the anchor contributes no MGF cost. -/
theorem observed_mgf (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (m : ℕ) (hm : 0 < m) (v : G → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1)
    (t : ℝ) (i : G) :
    (∑ x, Real.exp (t*(mark m v (bundle S B m i x)-signal B v i))) /
      Fintype.card (↥S × (Fin m → ↥B)) ≤ Real.exp (t^2/(8*m)) := by
  have : Nonempty ↥S := hS.to_subtype
  have : Nonempty ↥B := hB.to_subtype
  have hsig : signal B v i = Empirical.mean (fun b : ↥B => v (i+b)) := by
    simp [signal, Empirical.mean]
  rw [hsig]
  change (∑ x : ↥S × (Fin m → ↥B), Real.exp (t * (Empirical.empirical
    (fun b : ↥B => v (i+b)) x.2 - Empirical.mean (fun b : ↥B => v (i+b))))) / _ ≤ _
  rw [product_mean (A := ↥S) (fun h : Fin m → ↥B => Real.exp
    (t*(Empirical.empirical (fun b : ↥B => v (i+b)) h - Empirical.mean (fun b : ↥B => v (i+b)))))]
  exact Empirical.empirical_mgf m hm (fun b : ↥B => v (i+b)) (fun b => hv (i+b)) t

/-- Complete exponential-moment estimate on the rectangle of allowed endpoints. -/
theorem additive_mgf (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (m : ℕ) (hm : 0 < m) (v : G → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1)
    (t : ℝ) (k : ℕ) (M U : Finset G) :
    (∑ ij ∈ M ×ˢ U, Real.exp (t*(signal B v ij.2 - signal B v ij.1)) *
      ((kernel S B m)^k) ij.1 ij.2) ≤
      Real.sqrt (M.card : ℝ) * Real.sqrt (U.card : ℝ) *
        Real.exp ((k : ℝ)*t^2/(2*m)) := by
  have : Nonempty ↥S := hS.to_subtype
  have : Nonempty ↥B := hB.to_subtype
  let a := Real.exp ((2*t)^2/(8*m))
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hp := Sampling.posterior_path_mgf (bundle S B m) (signal B v) (mark m v) t ha ha
    (observed_mgf S B hS hB m hm v hv (2*t))
    (fun i => by
      have h := observed_mgf S B hS hB m hm v hv (-2*t) i
      convert h using 2
      ring) k M U
  refine hp.trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg M.card), Real.sqrt_mul (Nat.cast_nonneg U.card)]
  have ha' : Real.sqrt (a^k) * Real.sqrt (a^k) = Real.exp ((k:ℝ)*t^2/(2*m)) := by
    rw [Real.mul_self_sqrt (pow_nonneg ha k), ← Real.exp_nat_mul]
    congr 1
    ring
  rw [← ha']
  ring

theorem kernel_nonnegative (S B : Finset G) (m : ℕ) (i j : G) :
    0 ≤ kernel S B m i j := by
  unfold kernel Reversible.step Sampling.weight Sampling.count
  positivity

theorem kernel_rows (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (m : ℕ) (i : G) : ∑ j, kernel S B m i j = 1 := by
  have : Nonempty ↥S := hS.to_subtype
  have : Nonempty ↥B := hB.to_subtype
  have hn : (Fintype.card (↥S × (Fin m → ↥B)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  simp only [kernel, Reversible.step]
  rw [sum_comm]
  simp_rw [Sampling.weight_sum]
  simp only [Sampling.count, ← Finset.sum_div, ← Nat.cast_sum,
    sum_observationFiber, div_self hn]

theorem kernel_power_rows (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (m k : ℕ) (i : G) : ∑ j, ((kernel S B m)^k) i j = 1 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, kernel_rows S B hS hB m, mul_one]
    exact ih i

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem has_sample {H Z : Type*} [Fintype H] [DecidableEq Z]
    (obs : G → H → Z) (i : G) (z : Z) (h : Sampling.count obs i z ≠ 0) :
    ∃ x, obs i x = z := by
  classical
  have hc : observationFiber (obs i) z ≠ 0 := by
    intro hz
    apply h
    simp [Sampling.count, hz]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

theorem kernel_support (S B : Finset G) (m : ℕ) (i j : G)
    (h : kernel S B m i j ≠ 0) : j-i ∈ S-S := by
  classical
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro z _
  by_cases hi : Sampling.count (bundle S B m) i z = 0
  · simp [Sampling.weight, hi]
  by_cases hj : Sampling.count (bundle S B m) j z = 0
  · simp [Sampling.weight, hj]
  obtain ⟨x,hx⟩ := has_sample _ i z hi
  obtain ⟨y,hy⟩ := has_sample _ j z hj
  have he := congrArg Prod.fst (hx.trans hy.symm)
  change i + (x.1 : G) = j + (y.1 : G) at he
  apply False.elim (hn ?_)
  have hs : j-i = (x.1:G) - y.1 := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using he.symm)
  rw [hs]
  exact Finset.sub_mem_sub x.1.2 y.1.2

/-- The exact Minkowski support of all possible k-step locations. -/
def reach (S M : Finset G) : ℕ → Finset G
  | 0 => M
  | k+1 => reach S M k + (S-S)

omit [Fintype G] in
theorem reach_formula (S M : Finset G) (k : ℕ) : reach S M k = M + k • (S-S) := by
  induction k with
  | zero => simp [reach]
  | succ k ih => simp only [reach, ih, succ_nsmul, add_assoc]

theorem kernel_power_support (S B M : Finset G) (m k : ℕ) (i : G) (hi : i ∈ M) (j : G)
    (h : ((kernel S B m)^k) i j ≠ 0) : j ∈ reach S M k := by
  classical
  induction k generalizing j with
  | zero =>
    have hij : i=j := by by_contra hn; simp [hn] at h
    simpa [reach, ← hij] using hi
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hleft := ih l (left_ne_zero_of_mul hl)
    have hright := kernel_support S B m l j (right_ne_zero_of_mul hl)
    simpa [reach] using Finset.add_mem_add hleft hright


end R3.AdditivePath
