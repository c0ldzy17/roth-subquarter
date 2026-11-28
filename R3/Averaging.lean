import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Finite posterior estimates

Uniform states yield uniform posterior fibers after a deterministic observation.
We prove the entropy estimate used by the averaging argument, including empty
fibers; a later theorem instantiates the observation with additive differences.
-/

open Finset
open scoped BigOperators Pointwise
namespace R3

/-- Finite relative entropy is bounded by the logarithm of the size of the
observation alphabet relative to the number of equiprobable scenarios. We
allow unused observation values (fibers of weight zero). -/
theorem log_fiber_budget {ι : Type*} (D : Finset ι) (w : ι → ℝ)
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hD : D.Nonempty)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hsum : ∑ i ∈ D, w i = T) :
    (∑ i ∈ D, w i * Real.log (S / w i)) ≤ T * Real.log (S * D.card / T) := by
  let d : ℝ := D.card
  have hd : 0 < d := by
    change 0 < (D.card : ℝ)
    exact_mod_cast hD.card_pos
  have hterm (i : ι) (hi : i ∈ D) :
      w i * Real.log (S / w i) ≤
        w i * Real.log (S * d / T) + (T / d - w i) := by
    rcases (hw i hi).eq_or_lt with hz | hwi
    · simp [← hz, le_of_lt (div_pos hT hd)]
    have hlog : Real.log (S / w i) - Real.log (S * d / T) =
        Real.log (T / (d * w i)) := by
      rw [← Real.log_div (div_pos hS hwi).ne' (div_pos (mul_pos hS hd) hT).ne']
      congr 1
      field_simp
    have hbound := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hT (mul_pos hd hwi))) hwi.le
    have hcancel : w i * (T / (d * w i) - 1) = T / d - w i := by
      field_simp
    rw [hcancel, ← hlog] at hbound
    linarith
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    Finset.sum_const, nsmul_eq_mul]
  change T * Real.log (S * d / T) + (d * (T / d) - T) = T * Real.log (S * d / T)
  field_simp
  ring

/-- The cardinality of the fiber of a finite observation. -/
noncomputable def observationFiber {Ω D : Type*} [Fintype Ω] [DecidableEq D]
    (f : Ω → D) (v : D) : ℕ := (Finset.univ.filter (fun x => f x = v)).card

theorem sum_observationFiber {Ω D : Type*} [Fintype Ω] [Fintype D]
    [DecidableEq D] (f : Ω → D) :
    ∑ v, observationFiber f v = Fintype.card Ω := by
  classical
  simpa [observationFiber] using
    (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
       (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

/-- The generic posterior entropy estimate for a deterministic observation
of a uniformly random finite state. The left side is written as a sum so the
probability measure, normalization and empty-fiber convention are explicit. -/
theorem uniform_posterior_entropy {Ω D : Type*} [Fintype Ω] [Fintype D]
    [Nonempty Ω] [Nonempty D] [DecidableEq D] (f : Ω → D) {S : ℝ} (hS : 0 < S) :
    (∑ v, (observationFiber f v : ℝ) * Real.log (S / observationFiber f v)) /
      Fintype.card Ω ≤ Real.log (S * Fintype.card D / Fintype.card Ω) := by
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hΩ).2
  rw [mul_comm]
  simpa only [Finset.card_univ] using
    (log_fiber_budget Finset.univ (fun v => (observationFiber f v : ℝ)) hS hΩ
      Finset.univ_nonempty (fun _ _ => Nat.cast_nonneg _)
      (by exact_mod_cast sum_observationFiber f))

/-- A pathwise identity. The same estimator is observed in the forward and
reverse experiment. Subtracting the two sums leaves the change in its mean. -/
theorem forward_reverse_identity (k : ℕ) (b U : ℕ → ℝ) :
    b k - b 0 =
      (∑ j ∈ range k, (U j - b j)) - ∑ j ∈ range k, (U j - b (j+1)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub b k]
  apply Finset.sum_congr rfl
  intro i hi
  ring


section Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Hidden anchor and independent emissions, observed as offsets from the anchor. -/
def offsets (S B : Finset G) (m : ℕ) :
    (↥S × (Fin m → ↥B)) → (Fin m → ↥(B-S)) :=
  fun x i => ⟨(x.2 i : G) - (x.1 : G), Finset.sub_mem_sub (x.2 i).2 x.1.2⟩

/-- Once the anchor and all offsets are known, all emissions are determined. -/
theorem offsets_separate_emissions (S B : Finset G) (m : ℕ)
    {x y : ↥S × (Fin m → ↥B)} (h : offsets S B m x = offsets S B m y)
    (hs : x.1 = y.1) : x = y := by
  refine Prod.ext hs (funext fun i => Subtype.ext ?_)
  have heq := congrArg Subtype.val (congrFun h i)
  change (x.2 i : G) - (x.1 : G) = (y.2 i : G) - (y.1 : G) at heq
  rw [hs] at heq
  exact sub_left_inj.mp heq

/-- The compatible hidden anchors for an observation, with no multiplicities. -/
noncomputable def posteriorSeeds (S B : Finset G) (m : ℕ) (v : Fin m → ↥(B-S)) :
    Finset ↥S :=
  (Finset.univ.filter (fun x => offsets S B m x = v)).image Prod.fst

theorem posteriorSeeds_card (S B : Finset G) (m : ℕ) (v : Fin m → ↥(B-S)) :
    (posteriorSeeds S B m v).card = observationFiber (offsets S B m) v := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact offsets_separate_emissions S B m
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy

/-- The actual additive observation of the posterior-shift argument: observing
all differences loses at most m times the logarithmic growth from B to B−S
in the entropy of the hidden anchor. -/
theorem additive_posterior_entropy (S B : Finset G) (m : ℕ)
    (hS : S.Nonempty) (hB : B.Nonempty) :
    (∑ v : Fin m → ↥(B-S), ((posteriorSeeds S B m v).card : ℝ) *
      Real.log ((S.card : ℝ) / (posteriorSeeds S B m v).card)) /
      ((S.card : ℝ) * (B.card : ℝ)^m) ≤
      (m : ℝ) * Real.log (((B-S).card : ℝ) / B.card) := by
  classical
  have : Nonempty ↥S := hS.to_subtype
  have : Nonempty ↥B := hB.to_subtype
  have : Nonempty ↥(B-S) := (hB.sub hS).to_subtype
  have hS' : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hB' : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have h := uniform_posterior_entropy (offsets S B m) hS'
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] at h
  simp only [posteriorSeeds_card]
  refine h.trans_eq ?_
  rw [← Real.log_pow, div_pow]
  congr 1
  field_simp

end Additive

end R3
