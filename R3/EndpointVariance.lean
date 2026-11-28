import R3.Endpoint

/-! # Second moments from the two-sided path MGF -/

open Finset
open scoped BigOperators
namespace R3.EndpointVariance

/-- A deterministic comparison with a pair of exponentials. The freely
chosen cutoff keeps the cost logarithmic in the support enlargement. -/
theorem square_cutoff (x : ℝ) {a t : ℝ} (ha : 0 < a) (hta : 2 ≤ t*a) :
    x^2 ≤ a^2 + a^2 * Real.exp (-t*a) * (Real.exp (t*x) + Real.exp (-t*x)) := by
  have hpositive : 0 ≤ a^2 * Real.exp (-t*a) * (Real.exp (t*x) + Real.exp (-t*x)) := by positivity
  by_cases h : |x| ≤ a
  · exact (sq_le_sq₀ (abs_nonneg x) ha.le).2 h |> fun hh => by
      rw [sq_abs] at hh
      linarith
  have hxa : a ≤ |x| := (lt_of_not_ge h).le
  have hu : 0 ≤ |x|/a-1 := by rw [sub_nonneg, one_le_div ha]; exact hxa
  have he : |x|/a ≤ Real.exp (|x|/a-1) := by
    linarith [Real.add_one_le_exp (|x|/a-1)]
  have hp := pow_le_pow_left₀ (div_nonneg (abs_nonneg x) ha.le) he 2
  rw [div_pow, sq_abs, ← Real.exp_nat_mul] at hp
  have hexp : (2:ℝ) * (|x|/a-1) ≤ t*|x|-t*a := by
    have hmul := mul_le_mul_of_nonneg_right hta hu
    have hcancel : t*a*(|x|/a-1) = t*|x|-t*a := by field_simp
    rw [hcancel] at hmul
    exact hmul
  have hr : x^2 ≤ Real.exp (t*|x|-t*a) * a^2 :=
    (div_le_iff₀ (sq_pos_of_pos ha)).mp (hp.trans (Real.exp_le_exp.2 hexp))
  have hsign : Real.exp (t*|x|) ≤ Real.exp (t*x)+Real.exp (-t*x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-t*x)]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t*x)]
  have htail : Real.exp (t*|x|-t*a) * a^2 ≤
      a^2 * Real.exp (-t*a) * (Real.exp (t*x)+Real.exp (-t*x)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    convert mul_le_mul_of_nonneg_left hsign
      (mul_nonneg (sq_nonneg a) (Real.exp_pos (-t*a)).le) using 1 <;> ring
  linarith [hr.trans htail, sq_nonneg a]

/-- Absolute second moment with a multiplicative volume distortion R in the
Gaussian MGF. -/
theorem second_moment {I : Type*} (D : Finset I) (w f : I → ℝ)
    {M R v : ℝ} (hM : 0 < M) (hR : 1 ≤ R) (hv : 0 < v)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hsum : ∑ i ∈ D, w i = M)
    (hmgf : ∀ t : ℝ, (∑ i ∈ D, w i * Real.exp (t*f i)) ≤ M*R*Real.exp (v*t^2)) :
    (∑ i ∈ D, w i*(f i)^2) / M ≤ 27 * v * (1 + Real.log R) := by
  let L := 1 + Real.log R
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hR]
  have hLp : 0 < L := by linarith
  let r := Real.sqrt (v*L)
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hv hLp)
  have hrsq : r^2 = v*L := Real.sq_sqrt (mul_nonneg hv.le hLp.le)
  let t := L/r
  let a := 3*r
  have ha : 0 < a := by dsimp [a]; positivity
  have hta : t*a = 3*L := by dsimp [t,a]; field_simp
  have hcost : v*t^2 = L := by
    dsimp [t]
    rw [div_pow, ← mul_div_assoc, hrsq]
    field_simp
  have hsm :
      (∑ i ∈ D, w i*(f i)^2) ≤
        M*a^2 + a^2*Real.exp (-t*a) *
          ((∑ i ∈ D, w i*Real.exp (t*f i)) + ∑ i ∈ D, w i*Real.exp (-t*f i)) := by
    calc
      _ ≤ ∑ i ∈ D, w i*(a^2 + a^2 * Real.exp (-t*a) *
                (Real.exp (t*f i) + Real.exp (-t*f i))) :=
        sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (square_cutoff (f i) ha (by linarith)) (hw i hi))
      _ = _ := by
        rw [←hsum, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
  have hpair : ((∑ i ∈ D, w i*Real.exp (t*f i)) + ∑ i ∈ D, w i*Real.exp (-t*f i)) ≤
      2*(M*R*Real.exp (v*t^2)) := by
    have hp := hmgf t
    have hn := hmgf (-t)
    rw [neg_sq] at hn
    linarith
  have hcr : R * Real.exp (-t*a) * Real.exp (v*t^2) ≤ 1 := by
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hR), ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_zero, Real.exp_le_exp]
    change Real.log R + -t*a + v*t^2 ≤ 0
    rw [neg_mul, hta, hcost]
    dsimp [L]
    linarith [Real.log_nonneg hR]
  have hh := hsm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpair
      (mul_nonneg (sq_nonneg a) (Real.exp_pos (-t*a)).le)))
  have hc := mul_le_mul_of_nonneg_left hcr (by positivity : 0 ≤ 2*M*a^2)
  have hfinal : (∑ i ∈ D, w i*(f i)^2) ≤ 3*M*a^2 := by linarith
  apply (div_le_iff₀ hM).2
  refine hfinal.trans_eq ?_
  change 3*M*(3*r)^2 = 27*v*L*M
  nlinarith [congrArg (fun b : ℝ => M*b) hrsq]

end R3.EndpointVariance
