import R3.RelativeSpectrum
import R3.Reversible
import R3.Sampling
import R3.Empirical

/-! # Entropy increments for weighted reversible posterior walks. -/

open Finset Matrix
open scoped BigOperators
namespace R3.AdaptiveEntropy

noncomputable def entropy {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  -(∑ i, p i * Real.log (p i))

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]

/-- Test a reversible marked path against the geometric mean of arbitrary
start and end laws. -/
theorem geometric_mgf (w : X → X → Z → ℝ) (hw : ∀ i j z, 0 ≤ w i j z)
    (hsym : ∀ i j z, w i j z = w j i z) (b : X → ℝ) (u : Z → ℝ)
    (t : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ i, ∑ j, Reversible.errorStep w b u (2*t) i j ≤ a)
    (hr : ∀ i, ∑ j, Reversible.errorStep w b u (-2*t) i j ≤ a)
    (k : ℕ) (p q : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpn : ∑ i, p i = 1) (hqn : ∑ i, q i = 1) :
    ∑ ij : X × X, (Real.sqrt (p ij.1) * Real.sqrt (q ij.2) *
      (((Reversible.step w)^k) ij.1 ij.2)) * Real.exp (t*(b ij.2-b ij.1)) ≤ a^k := by
  let P := Reversible.step w
  let F := Reversible.errorStep w b u (2*t)
  let Q := (Reversible.errorStep w b u (-2*t)).transpose
  have hP (i j : X) : 0 ≤ P i j := sum_nonneg fun z _ => hw i j z
  have hF (i j : X) : 0 ≤ F i j := sum_nonneg fun z _ => mul_nonneg (hw i j z) (Real.exp_pos _).le
  have hQ (i j : X) : 0 ≤ Q i j := sum_nonneg fun z _ => mul_nonneg (hw j i z) (Real.exp_pos _).le
  have hd := Reversible.power_domination (Reversible.tilt P b t) F Q
    (fun i j => mul_nonneg (Real.exp_pos _).le (hP i j)) hF hQ
    (Reversible.marked_step_domination w hw hsym b u t) k
  have hf' : (∑ ij : X × X, p ij.1 * (F^k) ij.1 ij.2) ≤ a^k := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ i, p i * a^k := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Reversible.row_budget F hF ha hf k i) (hp i)
      _ = _ := by rw [← sum_mul,hpn,one_mul]
  have hq' : (∑ ij : X × X, q ij.2 * (Q^k) ij.1 ij.2) ≤ a^k := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ j, q j * a^k := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Reversible.col_budget Q hQ ha hr k j) (hq j)
      _ = _ := by rw [← sum_mul,hqn,one_mul]
  calc
    _ ≤ ∑ ij : X × X, Real.sqrt (p ij.1 * (F^k) ij.1 ij.2) *
        Real.sqrt (q ij.2 * (Q^k) ij.1 ij.2) := by
      apply sum_le_sum
      intro ij _
      have h := hd ij.1 ij.2
      rw [Reversible.tilt_power] at h
      rw [Real.sqrt_mul (hp _), Real.sqrt_mul (hq _)]
      have hi := mul_le_mul_of_nonneg_left h
        (mul_nonneg (Real.sqrt_nonneg (p ij.1)) (Real.sqrt_nonneg (q ij.2)))
      dsimp [P] at hi
      nlinarith only [hi]
    _ ≤ Real.sqrt (∑ ij : X × X, p ij.1 * (F^k) ij.1 ij.2) *
        Real.sqrt (∑ ij : X × X, q ij.2 * (Q^k) ij.1 ij.2) :=
      Real.sum_sqrt_mul_sqrt_le _ (fun ij => mul_nonneg (hp _) (Reversible.pow_nonnegative F hF k _ _))
        (fun ij => mul_nonneg (hq _) (Reversible.pow_nonnegative Q hQ k _ _))
    _ ≤ Real.sqrt (a^k)*Real.sqrt (a^k) :=
      mul_le_mul (Real.sqrt_le_sqrt hf') (Real.sqrt_le_sqrt hq') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (pow_nonneg ha k)

private theorem row_pow (T : Matrix X X ℝ) (hrow : ∀ i, ∑ j, T i j = 1)
    (k : ℕ) (i : X) : ∑ j, (T^k) i j = 1 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, show (∑ j, (T^k*T) i j) = ∑ j, ∑ z, (T^k) i z * T z j from rfl, sum_comm]
    simp_rw [← mul_sum,hrow,mul_one]
    exact ih i

omit [DecidableEq X] in
/-- Optimization of a finite endpoint Gibbs test. The output law q is the
actual end marginal, including all zero-mass states. -/
theorem entropy_drift (T : Matrix X X ℝ) (p q b : X → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hr : ∀ i, ∑ j, T i j = 1)
    (hp : ∀ i, 0 ≤ p i) (hpn : ∑ i, p i=1) (hq : ∀ j, q j=∑ i, p i*T i j)
    {c : ℝ} (hc : 0<c)
    (hmgf : ∀ t : ℝ, ∑ ij : X × X, (Real.sqrt (p ij.1)*Real.sqrt (q ij.2)*T ij.1 ij.2) *
      Real.exp (t*(b ij.2-b ij.1)) ≤ Real.exp (c*t^2)) :
    ((∑ j, q j*b j)-(∑ i, p i*b i))^2 ≤ 2*c*(entropy q-entropy p) := by
  let W : X × X → ℝ := fun ij => p ij.1*T ij.1 ij.2
  let B : X × X → ℝ := fun ij => Real.sqrt (p ij.1)*Real.sqrt (q ij.2)*T ij.1 ij.2
  have first (f : X → ℝ) : (∑ ij, W ij*f ij.1)=∑ i, p i*f i := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    dsimp [W]
    simp_rw [mul_right_comm (p i) _ (f i), ← mul_sum,hr,mul_one]
  have last (f : X → ℝ) : (∑ ij, W ij*f ij.2)=∑ j, q j*f j := by
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro j _
    change (∑ i, (p i*T i j)*f j)=_
    rw [← sum_mul,hq j]
  have hn : ∑ ij, W ij=1 := by simpa [hpn] using first (fun _ => 1)
  have hW (ij) : 0 ≤ W ij := mul_nonneg (hp _) (hT _ _)
  have hB (ij) : 0 ≤ B ij := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hT _ _)
  have pos (ij : X × X) (h : 0 < W ij) : 0 < p ij.1 ∧ 0 < T ij.1 ij.2 ∧ 0 < q ij.2 := by
    have hle : W ij ≤ q ij.2 := by
      rw [hq ij.2]
      exact single_le_sum (fun i _ => mul_nonneg (hp i) (hT i ij.2)) (mem_univ ij.1)
    have hh : 0 < T ij.1 ij.2 := by
      by_contra! he
      have he' := le_antisymm he (hT _ _)
      simp [W,he'] at h
    constructor
    · by_contra! H
      have he : p ij.1=0 := le_antisymm H (hp _)
      simp [W,he] at h
    · exact ⟨hh, h.trans_le hle⟩
  have kl : (∑ ij, W ij*Real.log (W ij/B ij))=(entropy q-entropy p)/2 := by
    have one (ij : X × X) : W ij*Real.log (W ij/B ij)=
        (W ij*Real.log (p ij.1)-W ij*Real.log (q ij.2))/2 := by
      by_cases h : W ij=0
      · simp [h]
      obtain ⟨hp',ht',hq'⟩ := pos ij (lt_of_le_of_ne (hW ij) (Ne.symm h))
      have hb' := mul_pos (mul_pos (Real.sqrt_pos.2 hp') (Real.sqrt_pos.2 hq')) ht'
      dsimp [W,B]
      rw [Real.log_div (mul_pos hp' ht').ne' hb'.ne', Real.log_mul hp'.ne' ht'.ne',
        Real.log_mul (mul_pos (Real.sqrt_pos.2 hp') (Real.sqrt_pos.2 hq')).ne' ht'.ne',
        Real.log_mul (Real.sqrt_pos.2 hp').ne' (Real.sqrt_pos.2 hq').ne',
        Real.log_sqrt hp'.le,Real.log_sqrt hq'.le]
      ring
    simp_rw [one]
    rw [← sum_div,sum_sub_distrib,first (fun i => Real.log (p i)),last (fun i => Real.log (q i))]
    unfold entropy
    ring
  let d := (∑ j, q j*b j) - ∑ i,p i*b i
  have linear (t : ℝ) : t*d ≤ (entropy q-entropy p)/2 + c*t^2 := by
    have h := R3.RelativeSpectrum.log_test W B (fun ij => Real.exp (t*(b ij.2-b ij.1))) hW hB
      (fun ij hx => by
        obtain ⟨ha,hb,hd⟩ := pos ij hx
        exact mul_pos (mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hd)) hb)
      (fun _ => Real.exp_pos _) hn (Real.exp_pos _) (hmgf t)
    simp_rw [Real.log_exp] at h
    rw [kl] at h
    have eq : (∑ ij, W ij*(t*(b ij.2-b ij.1)))=t*d := by
      dsimp [d]
      rw [← last b, ← first b, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro ij _
      ring
    rwa [eq] at h
  have h := linear (d/(2*c))
  have h' : 0 ≤ (entropy q-entropy p)/2 + c*(d/(2*c))^2 - (d/(2*c))*d := by linarith
  have hopt : (d/(2*c))*d-c*(d/(2*c))^2 = d^2/(4*c) := by field_simp; ring
  have hh : d^2/(4*c) ≤ (entropy q-entropy p)/2 := by rw [←hopt]; linarith
  have hfinal := (div_le_iff₀ (show 0<4*c by positivity)).1 hh
  change d^2 ≤ 2*c*(entropy q-entropy p)
  nlinarith only [hfinal]


/-- The squared drift is bounded by the increase in entropy times k/m.
The hypothesis is the one-step exponential estimate for the observed mark. -/
theorem weighted_path (w : X → X → Z → ℝ) (hw : ∀ i j z, 0 ≤ w i j z)
    (hsym : ∀ i j z, w i j z = w j i z)
    (hrows : ∀ i, ∑ j, Reversible.step w i j = 1)
    (b : X → ℝ) (u : Z → ℝ) {m : ℝ} (hm : 0 < m)
    (hobs : ∀ t i, ∑ j, Reversible.errorStep w b u t i j ≤ Real.exp (t^2/(8*m)))
    (k : ℕ) (hk : 0<k) (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hpn : ∑ i, p i=1) :
    let q := fun j => ∑ i, p i * ((Reversible.step w)^k) i j
    ((∑ j, q j*b j) - ∑ i, p i*b i)^2 ≤ ((k:ℝ)/m)*(entropy q-entropy p) := by
  let T := (Reversible.step w)^k
  let q := fun j => ∑ i, p i*T i j
  have hT := Reversible.pow_nonnegative (Reversible.step w) (fun i j => sum_nonneg (fun z _ => hw i j z)) k
  have hr := row_pow (Reversible.step w) hrows k
  have hq (j : X) : 0 ≤ q j := sum_nonneg fun i _ => mul_nonneg (hp i) (hT i j)
  have hqn : ∑ j, q j=1 := by
    dsimp [q,T]
    rw [sum_comm]
    simp_rw [← mul_sum,hr,mul_one]
    exact hpn
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have h := entropy_drift T p q b hT hr hp hpn (fun _ => rfl)
    (c := (k:ℝ)/(2*m)) (by positivity) (fun t => by
      have A := geometric_mgf w hw hsym b u t (Real.exp_pos _).le (hobs (2*t))
        (fun i => by simpa only [neg_mul, even_two.neg_pow] using hobs (-2*t) i) k p q hp hq hpn hqn
      refine A.trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring)
  convert h using 1; ring

/-- A finite sequence of source updates that overspend the threshold has
bounded reciprocal sample budget. -/
theorem adaptive_reciprocal {I : Type*} (s : Finset I) (d r : I → ℝ) {A Q : ℝ}
    (hA : 0 < A) (hstep : ∀ i ∈ s, A*r i ≤ d i) (hbudget : ∑ i ∈ s, d i ≤ Q) :
    (∑ i ∈ s, r i) ≤ Q/A := by
  apply (le_div_iff₀ hA).2
  rw [mul_comm,mul_sum]
  exact (sum_le_sum hstep).trans hbudget

/-- Cauchy--Schwarz over the actual entropy increments of the second law. -/
theorem adaptive_error {I : Type*} (s : Finset I) (d r e : I → ℝ) {P R C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i ∈ s, e i ≤ C * Real.sqrt (d i) * Real.sqrt (r i))
    (hP : ∑ i ∈ s, d i≤P) (hR : ∑ i ∈ s, r i≤R) :
    ∑ i ∈ s, e i ≤ C*Real.sqrt P*Real.sqrt R := by
  calc
    _ ≤ C*(∑ i ∈ s, Real.sqrt (d i)*Real.sqrt (r i)) := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => (he i hi).trans_eq (mul_assoc ..)
    _ ≤ C*(Real.sqrt (∑ i ∈ s, d i)*Real.sqrt (∑ i ∈ s, r i)) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le s hd hr) hC
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hP) (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC

/-- Telescoping the unconditional predictive-information bound along powers of two. -/
theorem dyadic_information (I : ℕ → ℝ) (m n : ℕ) {A Q : ℝ}
    (hbase : I m ≤ Q) (hstep : ∀ j < n, I (2^(j+1)*m)-I (2^j*m) ≤ A) :
    I (2^n*m) ≤ Q+n*A := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have h := ih (fun j hj => hstep j (by omega))
    have h' := hstep n (by omega)
    push_cast
    linarith

section Actual
variable {G S B : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    [Fintype S] [Fintype B] [Nonempty S] [Nonempty B]

/-- A seed may occur several times in the pushforward. This represents any
finite rational noise law, including laws obtained by posterior transitions. -/
def emissions (s : S → G) (noise : B → G) (m : ℕ)
    (i : G) (x : S × (Fin m → B)) : G × (Fin m → G) :=
  (i+s x.1, fun j => i+noise (x.2 j))

/-- The weighted starting-law entropy estimate for the actual additive
posterior sampler, with an arbitrary finite seed representation of the noise. -/
theorem additive_weighted_path (s : S → G) (noise : B → G) (m k : ℕ)
    (hm : 0<m) (hk : 0<k) (v : G → ℝ) (hv : ∀ y, v y ∈ Set.Icc 0 1)
    (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hpn : ∑ i, p i=1) :
    let w := Sampling.weight (emissions s noise m)
    let q := fun j => ∑ i, p i*((Reversible.step w)^k) i j
    let b := fun i => Empirical.mean (fun a => v (i+noise a))
    ((∑ j, q j*b j)-∑ i, p i*b i)^2 ≤ ((k:ℝ)/m)*(entropy q-entropy p) := by
  classical
  let obs := emissions s noise m
  let w := Sampling.weight obs
  let b := fun i => Empirical.mean (fun a => v (i+noise a))
  let u := fun (z : G × (Fin m → G)) => Empirical.empirical v z.2
  have hrow (i : G) : ∑ j, Reversible.step w i j = 1 := by
    change ∑ j, (∑ z, Sampling.weight obs i j z) = 1
    rw [sum_comm]
    simp_rw [Sampling.weight_sum, ← Finset.sum_div]
    have hs := Sampling.observed_sum obs (fun _ => (1:ℝ)) i
    simp at hs
    rw [hs]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    apply div_self
    positivity
  have hobs (t : ℝ) (i : G) : ∑ j, Reversible.errorStep w b u t i j ≤ Real.exp (t^2/(8*m)) := by
    rw [show (∑ j, Reversible.errorStep w b u t i j) = _ from Sampling.forward_mgf obs b u t i]
    let e := fun x : Fin m → B => Real.exp (t*(Empirical.empirical (fun a => v (i+noise a)) x-b i))
    change (∑ x : S × (Fin m → B), e x.2) / Fintype.card (S × (Fin m → B)) ≤ _
    have hs : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
    rw [mul_div_mul_left _ _ hs]
    exact Empirical.empirical_mgf m hm (fun a => v (i+noise a)) (fun _ => hv _) t
  exact weighted_path w (Sampling.weight_nonneg obs) (Sampling.weight_symm obs) hrow b u
    (by exact_mod_cast hm) hobs k hk p hp hpn

end Actual
end R3.AdaptiveEntropy
