import R3.ShiftLaw

/-! # The posterior shift law as a mixture over compatible anchor fibers -/

open Finset Matrix
open scoped BigOperators Pointwise
namespace R3.KernelAverage

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
open AdditivePath ShiftLaw

omit [Fintype G] in
/-- Matching entire observations is equivalent to matching offsets and setting
the relative state to the difference of the two anchor seeds. -/
theorem bundle_iff (S B : Finset G) (m : ℕ) (j : G) (x y : ↥S × (Fin m → ↥B)) :
    bundle S B m j y = bundle S B m 0 x ↔
      j = (x.1:G)-y.1 ∧ offsets S B m y = offsets S B m x := by
  constructor
  · intro h
    have h0 := congrArg Prod.fst h
    change j+(y.1:G) = 0+(x.1:G) at h0
    have hj : j = (x.1:G)-y.1 := (eq_sub_iff_add_eq).2 (by simpa using h0)
    refine ⟨hj, funext fun k => Subtype.ext ?_⟩
    have hk := congrFun (congrArg Prod.snd h) k
    change j+(y.2 k:G) = 0+(x.2 k:G) at hk
    change (y.2 k:G)-(y.1:G) = (x.2 k:G)-(x.1:G)
    rw [zero_add] at hk h0
    rw [← hk, ← h0]
    abel
  · rintro ⟨rfl, h⟩
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp [bundle]
    · have hk := congrArg Subtype.val (congrFun h k)
      change (y.2 k:G)-(y.1:G) = (x.2 k:G)-(x.1:G) at hk
      change (x.1:G) - y.1 + y.2 k = 0 + x.2 k
      rw [zero_add]
      calc
        _ = (x.1:G) + ((y.2 k:G) - y.1) := by abel
        _ = _ := by rw [hk]; abel

omit [Fintype G] in
theorem seed_sum {A : Type*} [AddCommMonoid A] (S B : Finset G) (m : ℕ)
    (v : Fin m → ↥(B-S)) (f : ↥S → A) :
    ∑ s ∈ posteriorSeeds S B m v, f s =
      ∑ y with offsets S B m y = v, f y.1 := by
  classical
  apply Finset.sum_image
  intro x hx y hy hxy
  exact offsets_separate_emissions S B m
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy

/-- Enumerate all states that realize one observed bundle, including their
multiplicities. -/
theorem given_observation (S B : Finset G) (m : ℕ) (x : ↥S × (Fin m → ↥B)) (f : G → ℝ) :
    (∑ j, Sampling.count (bundle S B m) j (bundle S B m 0 x) * f j) =
      ∑ s ∈ posteriorSeeds S B m (offsets S B m x), f ((x.1:G)-s) := by
  classical
  rw [seed_sum]
  simp only [Sampling.count, observationFiber, ← nsmul_eq_mul, ← Finset.sum_const]
  simp_rw [Finset.sum_filter, bundle_iff]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : offsets S B m y = offsets S B m x <;> simp [h]

theorem observation_mass (S B : Finset G) (m : ℕ) (x : ↥S × (Fin m → ↥B)) :
    (∑ j, Sampling.count (bundle S B m) j (bundle S B m 0 x)) =
      ((posteriorSeeds S B m (offsets S B m x)).card : ℝ) := by
  simpa using given_observation S B m x (fun _ => 1)

section Generic

variable {X H Z : Type*} [Fintype X] [Fintype H] [Fintype Z] [DecidableEq Z]

/-- Conditional expectation, expressed first on the original equiprobable draws. -/
theorem disintegrate (obs : X → H → Z) (i : X) (f : X → ℝ) :
    (∑ j, Reversible.step (Sampling.weight obs) i j * f j) =
      (∑ h, (∑ j, Sampling.count obs j (obs i h) * f j) /
        (∑ y, Sampling.count obs y (obs i h))) / Fintype.card H := by
  classical
  let n := Sampling.count obs
  let g := fun z => (∑ j, n j z * f j) / (∑ j, n j z)
  change _ = (∑ h, g (obs i h)) / _
  rw [← Sampling.observed_sum obs g i]
  simp only [Reversible.step, sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro z _
  change (∑ j, (n i z * n j z / ((Fintype.card H : ℝ) * ∑ y, n y z)) * f j) =
    n i z * ((∑ j, n j z * f j) / (∑ y, n y z)) / Fintype.card H
  let a : ℝ := Fintype.card H
  let b : ℝ := ∑ y, n y z
  change (∑ j, (n i z * n j z / (a*b)) * f j) = n i z * ((∑ j, n j z * f j)/b)/a
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  ring

end Generic

/-- The actual shift-law average is obtained by selecting a compatible seed
from each of two conditionally independent draws. All empty fibers contribute zero. -/
theorem law_mixture (S B : Finset G) (m : ℕ) (f : G → ℝ) :
    (∑ d, law S B m d * f d) =
      (∑ v : Fin m → ↥(B-S), (∑ s ∈ posteriorSeeds S B m v,
        ∑ y ∈ posteriorSeeds S B m v, f ((s:G)-y)) / (posteriorSeeds S B m v).card) /
        ((S.card:ℝ)*(B.card:ℝ)^m) := by
  classical
  rw [show (∑ d, law S B m d * f d) = _ from disintegrate (bundle S B m) 0 f]
  simp only [given_observation, observation_mass, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := offsets S B m)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro v _
  rw [Finset.sum_div, seed_sum]
  apply sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

end R3.KernelAverage
