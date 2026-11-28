import R3.AdaptivePhysicalStop

/-! Bayes disintegration of the anchored observation, in coordinates relative to the anchor. -/
open Finset
open scoped BigOperators Pointwise
namespace R3.RealShiftLaw
open AdaptiveEntropy
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def reflected (a : Law G) : Law G where
  val y := a.val (-y)
  nonneg y := a.nonneg _
  total := (Equiv.sum_comp (Equiv.neg G) a.val).trans a.total

noncomputable def noisyBatch (p : Law G) (m : ℕ) (y : G) : Law (Fin m → G) where
  val z := ∏ i, p.val (z i-y)
  nonneg z := prod_nonneg fun i _ => p.nonneg _
  total := by rw [←Fintype.sum_pow (fun z => p.val (z-y)), shift_sum, p.total, one_pow]

section Bayes
variable {X Z : Type*} [Fintype X] [Fintype Z]

noncomputable def observation (a : Law X) (ch : X → Law Z) : Law Z where
  val z := ∑ y, a.val y * (ch y).val z
  nonneg z := sum_nonneg fun y _ => mul_nonneg (a.nonneg _) ((ch y).nonneg _)
  total := by
    rw [sum_comm]
    simp_rw [←mul_sum, Law.total, mul_one, a.total]

noncomputable def posterior (a : Law X) (ch : X → Law Z) (z : Z) : Law X :=
  if h : (observation a ch).val z = 0 then a else
    { val := fun y => a.val y * (ch y).val z / (observation a ch).val z
      nonneg := fun y => div_nonneg (mul_nonneg (a.nonneg y) ((ch y).nonneg z)) ((observation a ch).nonneg z)
      total := by rw [←sum_div]; exact div_self h }

theorem bayes (a : Law X) (ch : X → Law Z) (z : Z) (y : X) :
    (observation a ch).val z * (posterior a ch z).val y = a.val y * (ch y).val z := by
  let μ := observation a ch
  by_cases hz : μ.val z = 0
  · have le : a.val y * (ch y).val z ≤ μ.val z :=
      single_le_sum (fun t _ => mul_nonneg (a.nonneg t) ((ch t).nonneg z)) (mem_univ y)
    change μ.val z * _ = _
    rw [hz,zero_mul]
    exact le_antisymm (mul_nonneg (a.nonneg _) ((ch y).nonneg _)) (le.trans_eq hz)
  · change μ.val z * (posterior a ch z).val y = _
    simp [posterior, show (observation a ch).val z ≠ 0 from hz]
    change μ.val z * (a.val y * (ch y).val z / μ.val z) = _
    field_simp

theorem posterior_ac (a : Law X) (ch : X → Law Z) (z y) :
    0 < (posterior a ch z).val y → 0 < a.val y := by
  by_cases hz : (observation a ch).val z=0
  · simp [posterior,hz]
  · intro h
    have hh := mul_pos (lt_of_le_of_ne ((observation a ch).nonneg _) (Ne.symm hz)) h
    rw [bayes] at hh
    exact pos_of_mul_pos_left hh ((ch y).nonneg _)

theorem bayes_pair (a : Law X) (ch : X → Law Z) (z y t) :
    (observation a ch).val z * ((posterior a ch z).val y*(posterior a ch z).val t) =
      (a.val y*(ch y).val z) * (a.val t*(ch t).val z)/(observation a ch).val z := by
  by_cases hz : (observation a ch).val z = 0
  · simp [hz]
  · rw [←mul_assoc,bayes]
    simp [posterior,hz,mul_div_assoc]

/-- Expected posterior relative entropy against the actual prior. -/
noncomputable def info (a : Law X) (ch : X → Law Z) : ℝ :=
  ∑ z, (observation a ch).val z * ∑ y, (posterior a ch z).val y *
    Real.log ((posterior a ch z).val y / a.val y)

theorem info_entropy (a : Law X) (ch : X → Law Z) :
    info a ch = entropy (observation a ch).val - ∑ y, a.val y * entropy (ch y).val := by
  let μ := observation a ch
  let post := posterior a ch
  have term (z y) : μ.val z * (post z).val y * Real.log ((post z).val y / a.val y) =
      a.val y * (ch y).val z * Real.log ((ch y).val z) -
      a.val y * (ch y).val z * Real.log (μ.val z) := by
    have hb := bayes a ch z y
    change μ.val z * (post z).val y = a.val y * (ch y).val z at hb
    rw [hb]
    by_cases h : a.val y * (ch y).val z = 0
    · simp [h]
    have hz := left_ne_zero_of_mul (hb.trans_ne h)
    have hy := left_ne_zero_of_mul h
    have he := right_ne_zero_of_mul h
    have hp : (post z).val y / a.val y = (ch y).val z / μ.val z := by
      apply (div_eq_div_iff hy hz).2
      linarith only [hb]
    rw [hp, Real.log_div he hz,mul_sub]
  unfold info
  change (∑ z, μ.val z * ∑ y, (post z).val y * Real.log ((post z).val y/a.val y)) = _
  conv_lhs => simp only [mul_sum, ←mul_assoc]
  simp only [term, sum_sub_distrib, ←sum_mul]
  conv_lhs => lhs; rw [sum_comm]
  change _ - ∑ z, μ.val z * Real.log (μ.val z) = _
  unfold entropy
  simp_rw [mul_neg, sum_neg_distrib, sub_neg_eq_add]
  simp_rw [mul_assoc, ←mul_sum]
  ring

end Bayes

noncomputable def relativeObs (a p : Law G) (m : ℕ) := observation (reflected a) (noisyBatch p m)
noncomputable def relativePost (a p : Law G) (m : ℕ) := posterior (reflected a) (noisyBatch p m)
noncomputable def relativeInfo (a p : Law G) (m : ℕ) := info (reflected a) (noisyBatch p m)

private theorem likelihood_recenter (a p : Law G) (m : ℕ) (z : Fin m → G) (s y : G) :
    likelihood a p m (y+s) (s, fun j => z j+s) =
      (reflected a).val y * (noisyBatch p m y).val z := by
  change a.val (s-(y+s)) * (∏ j, p.val ((z j+s)-(y+s))) = _
  simp only [add_sub_add_right_eq_sub, show s-(y+s)=-y by abel]
  rfl

private theorem centered_edge (a p : Law G) (m : ℕ) (z : Fin m → G) (s d : G) :
    jointEdge (likelihood a p m) 0 d (s, fun j => z j+s) =
      (relativeObs a p m).val z * ((relativePost a p m z).val (-s) *
        (relativePost a p m z).val (d+(-s))) := by
  unfold relativeObs relativePost
  rw [bayes_pair]
  unfold jointEdge
  have trans (u : G) : likelihood a p m u (s, fun j => z j+s) =
      (reflected a).val (u-s) * (noisyBatch p m (u-s)).val z := by
    simpa using likelihood_recenter a p m z s (u-s)
  simp_rw [trans,zero_sub,sub_eq_add_neg]
  congr 1
  change (∑ u, (reflected a).val (u+ -s) * (noisyBatch p m (u+ -s)).val z) =
    ∑ y, (reflected a).val y * (noisyBatch p m y).val z
  exact Equiv.sum_comp (Equiv.addRight (-s)) (fun y => (reflected a).val y*(noisyBatch p m y).val z)

/-- Identifies the physical shift kernel with the difference of two draws from the same
centered posterior, even when some emissions have zero probability. -/
theorem physical_posterior (a p : Law G) (m : ℕ) (d : G) :
    (displacement a p m).val d = posteriorDisplacement (relativeObs a p m).val
      (fun z => (relativePost a p m z).val) d := by
  change (∑ z, jointEdge (likelihood a p m) 0 d z) = _
  rw [Fintype.sum_prod_type]
  have shift (s : G) : (∑ z : Fin m → G, jointEdge (likelihood a p m) 0 d (s,z)) =
      ∑ z : Fin m → G, jointEdge (likelihood a p m) 0 d (s,fun i => z i+s) := by
    exact (Equiv.sum_comp (Equiv.piCongrRight (fun _ => Equiv.addRight s))
      (fun z => jointEdge (likelihood a p m) 0 d (s,z))).symm
  simp_rw [shift,centered_edge]
  rw [sum_comm]
  unfold posteriorDisplacement
  apply sum_congr rfl
  intro z _
  rw [←mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.neg G) (fun y =>
    (relativePost a p m z).val y * (relativePost a p m z).val (d+y))

end R3.RealShiftLaw
