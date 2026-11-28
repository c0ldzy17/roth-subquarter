import R3.EndpointVariance
import R3.RootEmpirical

/-! # The conditional square-root estimate for the posterior walk -/

open Finset Matrix
open scoped BigOperators Pointwise

namespace R3.RootPath

/-- Reverse triangle inequality for finite weighted quadratic means. -/
theorem quadratic_means {I : Type*} (D : Finset I) (w u v : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |Real.sqrt (∑ i ∈ D, w i*(u i)^2) - Real.sqrt (∑ i ∈ D, w i*(v i)^2)| ≤
      Real.sqrt (∑ i ∈ D, w i*(u i-v i)^2) := by
  let U := ∑ i ∈ D, w i*(u i)^2
  let V := ∑ i ∈ D, w i*(v i)^2
  let Z := ∑ i ∈ D, w i*u i*v i
  have hU : 0 ≤ U := sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hV : 0 ≤ V := sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hC := Real.sum_mul_le_sqrt_mul_sqrt D (fun i => Real.sqrt (w i)*u i)
    (fun i => Real.sqrt (w i)*v i)
  have hmul (i : I) : (Real.sqrt (w i)*u i)*(Real.sqrt (w i)*v i) = w i*u i*v i := by
    calc
      _ = (Real.sqrt (w i))^2*u i*v i := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i)]
  simp only [hmul, mul_pow, Real.sq_sqrt (hw _)] at hC
  change Z ≤ Real.sqrt U * Real.sqrt V at hC
  have hvar : ∑ i ∈ D, w i*(u i-v i)^2 = U+V-2*Z := by
    dsimp [U,V,Z]
    rw [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  apply Real.abs_le_sqrt
  rw [hvar]
  change (Real.sqrt U-Real.sqrt V)^2 ≤ _
  nlinarith [Real.sq_sqrt hU, Real.sq_sqrt hV]

open AdditivePath

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- Mean of the square-root empirical estimator conditional on the position. -/
noncomputable def rootSignal (B : Finset G) (v : G → ℝ) (m : ℕ) (i : G) : ℝ :=
  (∑ x : Fin m → ↥B, Real.sqrt (Empirical.empirical (fun b : ↥B => v (i+b)) x)) /
    Fintype.card (Fin m → ↥B)

omit [Fintype G] [DecidableEq G] in
private theorem root_observed_mgf (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (m : ℕ) (hm : 0 < m) (v : G → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1) (t : ℝ) (i : G) :
    (∑ x, Real.exp (t * (Real.sqrt (mark m v (bundle S B m i x)) - rootSignal B v m i))) /
      Fintype.card (↥S × (Fin m → ↥B)) ≤ Real.exp (t^2/(2*m)) := by
  have : Nonempty ↥S := hS.to_subtype
  have : Nonempty ↥B := hB.to_subtype
  have hs := R3.RootEmpirical.sqrt_empirical_mgf hm (fun b : ↥B => v (i+b))
    (fun b => hv (i+b)) t
  let f := fun x : Fin m → ↥B => Real.exp (t*(Real.sqrt
    (Empirical.empirical (fun b : ↥B => v (i+b)) x)-rootSignal B v m i))
  change (∑ x : ↥S × (Fin m → ↥B), f x.2) / Fintype.card (↥S × (Fin m → ↥B)) ≤ _
  have hsp : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, Fintype.card_coe]
  rw [mul_div_mul_left _ _ hsp]
  exact hs

theorem root_path_mgf (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (m : ℕ) (hm : 0 < m) (v : G → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1) (t : ℝ)
    (k : ℕ) (M U : Finset G) :
    (∑ ij ∈ M ×ˢ U, Real.exp (t*(rootSignal B v m ij.2-rootSignal B v m ij.1)) *
      ((kernel S B m)^k) ij.1 ij.2) ≤ Real.sqrt (M.card:ℝ)*Real.sqrt (U.card:ℝ)*
      Real.exp (2*(k:ℝ)*t^2/m) := by
  have : Nonempty ↥S := hS.to_subtype
  have : Nonempty ↥B := hB.to_subtype
  let a := Real.exp ((2*t)^2/(2*m))
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hp := Sampling.posterior_path_mgf (bundle S B m) (rootSignal B v m)
    (fun z => Real.sqrt (mark m v z)) t ha ha
    (root_observed_mgf S B hS hB m hm v hv (2*t))
    (fun i => by
      have h := root_observed_mgf S B hS hB m hm v hv (-2*t) i
      convert h using 2
      ring) k M U
  refine hp.trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg M.card), Real.sqrt_mul (Nat.cast_nonneg U.card)]
  have he : Real.sqrt (a^k)*Real.sqrt (a^k) = Real.exp (2*(k:ℝ)*t^2/m) := by
    rw [Real.mul_self_sqrt (pow_nonneg ha k), ← Real.exp_nat_mul]
    congr 1
    ring
  rw [← he]
  ring

/-- Stability of the quadratic means under a uniformly biased proxy at each endpoint. -/
theorem biased_quadratic_means {I : Type*} (D : Finset I) (w u v a b : I → ℝ)
    {e V : ℝ} (he : 0 ≤ e) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i ∈ D, w i = 1)
    (hu : ∀ i, |a i-u i| ≤ e) (hv : ∀ i, |b i-v i| ≤ e)
    (hV : ∑ i ∈ D, w i*(a i-b i)^2 ≤ V) :
    |Real.sqrt (∑ i ∈ D, w i*(u i)^2) - Real.sqrt (∑ i ∈ D, w i*(v i)^2)| ≤
      Real.sqrt (2*V+8*e^2) := by
  have hi (i:I) : (u i-v i)^2 ≤ 2*(a i-b i)^2+8*e^2 := by
    let c := (u i-a i)-(v i-b i)
    have hc : |c| ≤ 2*e := calc
      _ ≤ |u i-a i|+|v i-b i| := abs_sub _ _
      _ ≤ _ := by rw [abs_sub_comm (u i), abs_sub_comm (v i)]; linarith [hu i, hv i]
    have hc2 := (sq_le_sq₀ (abs_nonneg c) (by positivity : 0 ≤ 2*e)).2 hc
    rw [sq_abs] at hc2
    have hsq := sq_nonneg (c - (a i-b i))
    dsimp [c] at hc2 hsq
    nlinarith
  refine (quadratic_means D w u v hw).trans (Real.sqrt_le_sqrt ?_)
  calc
    _ ≤ ∑ i ∈ D, w i*(2*(a i-b i)^2+8*e^2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)
    _ = 2*(∑ i ∈ D, w i*(a i-b i)^2) + 8*e^2 := by
      calc
        _ = (∑ i ∈ D, 2*(w i*(a i-b i)^2)) + ∑ i ∈ D, w i*(8*e^2) := by
          rw [← Finset.sum_add_distrib]
          apply sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := by linarith

omit [Fintype G] [DecidableEq G] in
private theorem root_bias (B : Finset G) (hB : B.Nonempty) (v : G → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc 0 1) (m : ℕ) (hm : 0 < m) (i : G) :
    |rootSignal B v m i - Real.sqrt (signal B v i)| ≤ Real.sqrt (8*Real.exp (1/2)/m) := by
  have : Nonempty ↥B := hB.to_subtype
  simpa only [rootSignal, signal, Empirical.mean, Fintype.card_coe] using
    (RootEmpirical.sqrt_empirical_bias hm (fun b : ↥B => v (i+b)) (fun b => hv (i+b)))

omit [Fintype G] in
private theorem initial_subset_reach (S M : Finset G) (hS:S.Nonempty) (k:ℕ) :
    M ⊆ reach S M k := by
  obtain ⟨s,hs⟩ := hS
  have hz : (0:G) ∈ S-S := by simpa using Finset.sub_mem_sub hs hs
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro i hi
    simpa [reach] using Finset.add_mem_add (ih hi) hz

/-- Full square-root support-growth bound on a uniform starting set, including
the endpoint averages and a single absolute constant. -/
theorem additive_sqrt_walk (S B M : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (hM : M.Nonempty) (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (v : G → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1) :
    |Real.sqrt ((∑ i ∈ M, ∑ j, ((kernel S B m)^k) i j * signal B v j) / M.card) -
      Real.sqrt ((∑ i ∈ M, signal B v i) / M.card)| ≤
      Real.sqrt ((108+64*Real.exp (1/2))*(k:ℝ)/m *
        (1+Real.log (((M + k • (S-S)).card:ℝ)/M.card))) := by
  classical
  let U := reach S M k
  let D := M ×ˢ U
  let P := (kernel S B m)^k
  let n : ℝ := M.card
  let q : ℝ := U.card
  let R := Real.sqrt q/Real.sqrt n
  let w := fun ij : G × G => P ij.1 ij.2 / n
  let g := fun i : G => rootSignal B v m i
  have hn : 0 < n := by change 0 < (M.card:ℝ); exact_mod_cast hM.card_pos
  have hnq : n ≤ q := by
    change (M.card : ℝ) ≤ ((reach S M k).card : ℝ)
    exact_mod_cast Finset.card_le_card (initial_subset_reach S M hS k)
  have hq : 0 < q := hn.trans_le hnq
  have hR : 1 ≤ R := (one_le_div (Real.sqrt_pos.2 hn)).2 (Real.sqrt_le_sqrt hnq)
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hP (i j:G) : 0 ≤ P i j := Reversible.pow_nonnegative _ (kernel_nonnegative S B m) k i j
  have hw (ij:G × G) : 0 ≤ w ij := div_nonneg (hP _ _) hn.le
  have hrestrict (i:G) (hi:i∈M) (f:G→ℝ) :
      (∑ j ∈ U, P i j * f j) = ∑ j, P i j * f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : P i j = 0 := by
      by_contra hne
      exact hj (kernel_power_support S B M m k i hi j hne)
    rw [hz, zero_mul]
  have hrows (i:G) (hi:i∈M) : ∑ j ∈ U, P i j = 1 := by
    simpa only [mul_one, P, kernel_power_rows S B hS hB] using hrestrict i hi (fun _ => 1)
  have hmass : (∑ ij ∈ D, P ij.1 ij.2) = n := by
    rw [show D = M ×ˢ U from rfl, Finset.sum_product]
    calc
      _ = ∑ _i ∈ M, (1:ℝ) := sum_congr rfl (fun i hi => hrows i hi)
      _ = _ := by simp [n]
  have hprob : ∑ ij ∈ D, w ij = 1 := by
    simp only [w, ← Finset.sum_div, hmass, div_self hn.ne']
  have hg (t:ℝ) : (∑ ij ∈ D, P ij.1 ij.2 * Real.exp (t*(g ij.2-g ij.1))) ≤
      n*R*Real.exp ((2*k/m)*t^2) := by
    have h := root_path_mgf S B hS hB m hm v hv t k M U
    have hnr : n*R = Real.sqrt n * Real.sqrt q := by
      dsimp [R]
      field_simp
      nlinarith [Real.sq_sqrt hn.le]
    rw [hnr]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro ij _
      exact mul_comm _ _
    · dsimp [n,q]
      congr 2
      ring
  have hs := EndpointVariance.second_moment D (fun ij => P ij.1 ij.2) (fun ij => g ij.2-g ij.1)
    hn hR (by positivity : 0 < (2*(k:ℝ)/m)) (fun ij _ => hP _ _) hmass hg
  have hs' : (∑ ij ∈ D, w ij*(g ij.2-g ij.1)^2) ≤ 27*(2*(k:ℝ)/m)*(1+Real.log R) := by
    rw [Finset.sum_div] at hs
    simpa only [w, div_mul_eq_mul_div] using hs
  let e := Real.sqrt (8*Real.exp (1/2)/m)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hSg (i:G) : 0 ≤ signal B v i :=
    div_nonneg (sum_nonneg (fun b _ => (hv (i+b)).1)) (Nat.cast_nonneg _)
  have h := biased_quadratic_means D w (fun ij => Real.sqrt (signal B v ij.2))
    (fun ij => Real.sqrt (signal B v ij.1)) (fun ij => g ij.2) (fun ij => g ij.1)
    he hw hprob (fun ij => root_bias B hB v hv m hm ij.2)
    (fun ij => root_bias B hB v hv m hm ij.1) hs'
  simp only [Real.sq_sqrt (hSg _)] at h
  have heq (f : G × G → ℝ) : (∑ ij ∈ D, w ij * f ij) =
      (∑ i ∈ M, ∑ j ∈ U, P i j * f (i,j)) / n := by
    rw [show D = M ×ˢ U from rfl, Finset.sum_product]
    simp only [w, div_mul_eq_mul_div, Finset.sum_div]
  rw [heq, heq] at h
  have ha : (∑ i ∈ M, ∑ j ∈ U, P i j * signal B v j) =
      ∑ i ∈ M, ∑ j, P i j * signal B v j := sum_congr rfl (fun i hi => hrestrict i hi _)
  have hb : (∑ i ∈ M, ∑ j ∈ U, P i j * signal B v i) = ∑ i ∈ M, signal B v i :=
    sum_congr rfl fun i hi => by rw [← sum_mul, hrows i hi, one_mul]
  simp only at h
  rw [ha, hb] at h
  refine h.trans (Real.sqrt_le_sqrt ?_)
  have hel : e^2 = 8*Real.exp (1/2)/m := Real.sq_sqrt (by positivity)
  have hlogq : 0 ≤ Real.log (q/n) := Real.log_nonneg ((one_le_div hn).2 hnq)
  have hlogR : Real.log R = Real.log (q/n)/2 := by
    simp only [R, Real.log_div (Real.sqrt_pos.2 hq).ne' (Real.sqrt_pos.2 hn).ne',
       Real.log_div hq.ne' hn.ne', Real.log_sqrt hq.le, Real.log_sqrt hn.le]
    ring
  rw [hel, hlogR, ← reach_formula]
  change _ ≤ (108+64*Real.exp (1/2))*(k:ℝ)/m*(1+Real.log (q/n))
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hepos := Real.exp_pos (1/2)
  field_simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-1) hepos.le,
    mul_nonneg (mul_nonneg hkr.le hepos.le) hlogq, mul_nonneg hkr.le hlogq]


end R3.RootPath
