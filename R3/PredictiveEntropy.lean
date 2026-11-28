import R3.AdaptiveEntropy

/-! # Predictive information of a batch of fresh shifted emissions -/

open Finset
open scoped BigOperators
namespace R3.AdaptiveEntropy

/-- Gibbs' inequality in the finite form including zero probabilities. -/
theorem entropy_cross {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpn : ∑ i, p i=1) (hqn : ∑ i, q i=1) (hac : ∀ x, 0<p x → 0<q x) :
    entropy p ≤ -(∑ x, p x*Real.log (q x)) := by
  have t := R3.RelativeSpectrum.log_test p q (fun _ => (1:ℝ)) hp hq hac
    (fun _ => zero_lt_one) hpn zero_lt_one (by simpa using hqn.le)
  simp at t
  have eq (x : X) : p x*Real.log (p x/q x)=p x*Real.log (p x)-p x*Real.log (q x) := by
    by_cases h : p x = 0
    · simp [h]
    have hpos := lt_of_le_of_ne (hp x) (Ne.symm h)
    rw [Real.log_div h (hac x hpos).ne',mul_sub]
  simp_rw [eq] at t
  rw [sum_sub_distrib] at t
  unfold entropy
  linarith

/-- Entropy of a mixture is at least the mean component entropy. -/
theorem entropy_mixture {I X : Type*} [Fintype I] [Fintype X]
    (a : I → ℝ) (r : I → X → ℝ) (ha : ∀ i, 0≤a i) (han : ∑ i,a i=1)
    (hr : ∀ i x, 0≤r i x) (hrn : ∀ i, ∑ x, r i x=1) :
    ∑ i, a i*entropy (r i) ≤ entropy (fun x => ∑ i, a i*r i x) := by
  let q := fun x => ∑ i, a i*r i x
  have hq x : 0 ≤ q x := sum_nonneg fun i _ => mul_nonneg (ha i) (hr i x)
  have hqn : ∑ x, q x=1 := by
    dsimp [q]
    rw [sum_comm]
    simp_rw [← mul_sum,hrn,mul_one]
    exact han
  have one (i : I) : a i*entropy (r i) ≤ -a i*(∑ x, r i x*Real.log (q x)) := by
    by_cases h : a i = 0
    · simp [h]
    have apos := lt_of_le_of_ne (ha i) (Ne.symm h)
    have hac (x : X) (hx : 0<r i x) : 0<q x :=
      (mul_pos apos hx).trans_le (single_le_sum (fun j _ => mul_nonneg (ha j) (hr j x)) (mem_univ i))
    have tt := mul_le_mul_of_nonneg_left (entropy_cross (r i) q (hr i) hq (hrn i) hqn hac) (ha i)
    simpa only [mul_neg,neg_mul] using tt
  calc
    _ ≤ ∑ i, -a i*(∑ x, r i x*Real.log (q x)) := sum_le_sum fun i _ => one i
    _ = entropy q := by
      unfold entropy
      simp_rw [neg_mul, mul_sum, ← mul_assoc]
      rw [Finset.sum_neg_distrib,sum_comm]
      congr 1
      apply sum_congr rfl
      intro x _
      rw [← sum_mul]

noncomputable def marginal {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (p : (Fin m→X) → ℝ) (i : Fin m) (x : X) : ℝ :=
  ∑ a, if a i = x then p a else 0

private theorem marginal_sum {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (p : (Fin m→X)→ℝ) (i : Fin m) (v : X→ℝ) :
    ∑ x, marginal p i x*v x=∑ a, p a*v (a i) := by
  simp only [marginal, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

/-- Entropy subadditivity for a joint finite law on an arbitrary finite
batch; its coordinate marginals are computed directly from the law. -/
theorem batch_subadditive {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (p : (Fin m→X) → ℝ) (hp : ∀ a, 0≤p a) (hpn : ∑ a, p a=1) :
    entropy p ≤ ∑ i, entropy (marginal p i) := by
  let q := fun a : Fin m→X => ∏ i, marginal p i (a i)
  have hmar (i : Fin m) (x : X) : 0 ≤ marginal p i x :=
    sum_nonneg fun j _ => by split <;> simp [hp]
  have hq (a) : 0 ≤ q a := prod_nonneg fun i _ => hmar i _
  have hmn (i : Fin m) : ∑ x, marginal p i x=1 := by
    simpa [hpn] using marginal_sum p i (fun _ => 1)
  have hqn : ∑ a, q a=1 := by
    dsimp [q]
    rw [← Fintype.prod_sum]
    simp [hmn]
  have coord (a : Fin m→X) (h : 0<p a) (i : Fin m) : 0 < marginal p i (a i) := by
    apply h.trans_le
    unfold marginal
    have h := single_le_sum (s := (univ : Finset (Fin m→X))) (f := fun j => if j i=a i then p j else 0)
      (fun j _ => by split <;> simp [hp]) (mem_univ a)
    simpa using h
  have t := entropy_cross p q hp hq hpn hqn (fun a h => prod_pos (fun i _ => coord a h i))
  have point (a : Fin m→X) : p a*Real.log (q a)=∑ i, p a*Real.log (marginal p i (a i)) := by
    by_cases h : p a=0
    · simp [h]
    dsimp [q]
    rw [Real.log_prod (fun i _ => (coord a (lt_of_le_of_ne (hp a) (Ne.symm h)) i).ne'),mul_sum]
  apply t.trans_eq
  simp_rw [point]
  rw [sum_comm]
  unfold entropy
  rw [sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  exact (marginal_sum p i (fun x => Real.log (marginal p i x))).symm

section Posterior
variable {G Z : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype Z]

/-- The unconditional noise law after posterior resampling and one further
independent emission, written directly in terms of the full posteriors. -/
noncomputable def reemission (a : Z → ℝ) (post : Z → G → ℝ) (noise : G → ℝ) (x : G) : ℝ :=
  ∑ zy : Z × G, (a zy.1*post zy.1 zy.2)*(∑ y, post zy.1 y*noise (x+zy.2-y))

noncomputable def predictive (post : Z → G → ℝ) (noise : G → ℝ) (z : Z) (x : G) : ℝ :=
  ∑ y, post z y*noise (x-y)

noncomputable def predictiveBatch (m : ℕ) (post : Z → G → ℝ) (noise : G → ℝ)
    (z : Z) (x : Fin m→G) : ℝ :=
  ∑ y, post z y*∏ i, noise (x i-y)

omit [DecidableEq G] in
private theorem shift_sum (f : G → ℝ) (y : G) : (∑ x, f (x-y))=∑ x, f x := by
  simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-y)) f

omit [Fintype Z] [DecidableEq G] in
private theorem pred_sum (post : Z→G→ℝ) (noise : G→ℝ)
    (hpn : ∀ z, ∑ y, post z y=1) (hn : ∑ y, noise y=1) (z : Z) :
    ∑ x, predictive post noise z x=1 := by
  unfold predictive
  rw [sum_comm]
  simp_rw [← mul_sum,shift_sum,hn,mul_one,hpn]

omit [DecidableEq G] in
/-- Conditional on the observation, recenter the fresh emission by an
independent posterior copy; concavity of finite entropy bounds the cost. -/
theorem predictive_single (a : Z → ℝ) (post : Z → G → ℝ) (noise : G → ℝ)
    (ha : ∀ z, 0≤a z) (han : ∑ z,a z=1) (hp : ∀ z y, 0≤post z y)
    (hpn : ∀ z, ∑ y,post z y=1) (hn : ∀ y, 0≤noise y) (hnn : ∑ y,noise y=1) :
    ∑ z, a z*entropy (predictive post noise z) ≤ entropy (reemission a post noise) := by
  let w := fun zy : Z × G => a zy.1*post zy.1 zy.2
  let r := fun (zy : Z × G) (x : G) => predictive post noise zy.1 (x+zy.2)
  have hw : ∑ zy, w zy=1 := by
    dsimp [w]
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,hpn,mul_one,han]
  have hr (zy : Z×G) : ∑ x, r zy x=1 := by
    dsimp [r]
    exact (Equiv.sum_comp (Equiv.addRight zy.2) (predictive post noise zy.1)).trans (pred_sum post noise hpn hnn _)
  have he (zy : Z × G) : entropy (r zy)=entropy (predictive post noise zy.1) := by
    unfold entropy
    exact congrArg Neg.neg (Equiv.sum_comp (Equiv.addRight zy.2)
      (fun x => predictive post noise zy.1 x*Real.log (predictive post noise zy.1 x)))
  have h := entropy_mixture w r (fun zy => mul_nonneg (ha _) (hp _ _)) hw
    (fun zy x => sum_nonneg fun y _ => mul_nonneg (hp _ _) (hn _)) hr
  simp_rw [he] at h
  rw [Fintype.sum_prod_type] at h
  dsimp [w] at h
  simp_rw [mul_right_comm (a _) (post _ _) _, ← mul_sum,hpn,mul_one] at h
  unfold reemission
  convert h using 2
  funext x
  apply sum_congr rfl
  intro zy _
  dsimp [r,predictive]
  ring

omit [Fintype Z] in
private theorem batch_marginal (m : ℕ) (post : Z→G→ℝ) (noise : G→ℝ)
    (hn : ∑ x,noise x=1) (z : Z) (i : Fin m) (x : G) :
    marginal (predictiveBatch m post noise z) i x=predictive post noise z x := by
  classical
  unfold marginal predictiveBatch predictive
  have splitSum (v : Fin m→G) : (if v i=x then ∑ y, post z y*(∏ j, noise (v j-y)) else 0)=
      ∑ y, post z y*(if v i=x then (∏ j, noise (v j-y)) else 0) := by
    split <;> simp_all
  simp_rw [splitSum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum]
  congr 1
  let f := fun (j : Fin m) (g : G) => (if j=i then (if g=x then (1:ℝ) else 0) else 1)*noise (g-y)
  have eq (v : Fin m→G) : (if v i=x then ∏ j, noise (v j-y) else 0) = ∏ j, f j (v j) := by
    dsimp [f]
    rw [prod_mul_distrib]
    simp
  simp_rw [eq]
  rw [← Fintype.prod_sum]
  have coord (j : Fin m) : ∑ g,f j g=if j=i then noise (x-y) else 1 := by
    by_cases hj : j=i
    · simp [f,hj,ite_mul]
    · simp [f,hj,shift_sum,hn]
  simp [coord]

/-- Full batch form of the predictive-information inequality (B).
The left side is the mean conditional entropy of the next m emissions
minus their entropy given the hidden state. -/
theorem predictive_information (m : ℕ) (a : Z → ℝ) (post : Z → G → ℝ) (noise : G → ℝ)
    (ha : ∀ z, 0≤a z) (han : ∑ z,a z=1) (hp : ∀ z y, 0≤post z y)
    (hpn : ∀ z, ∑ y,post z y=1) (hn : ∀ y, 0≤noise y) (hnn : ∑ y,noise y=1) :
    (∑ z, a z*entropy (predictiveBatch m post noise z))-(m:ℝ)*entropy noise
      ≤ m*(entropy (reemission a post noise)-entropy noise) := by
  have hb (z : Z) : ∑ v,predictiveBatch m post noise z v=1 := by
    unfold predictiveBatch
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hs (y : G) : (∑ v : Fin m→G, ∏ i, noise (v i-y))=1 := by
      rw [← Fintype.sum_pow (fun g => noise (g-y)),shift_sum,hnn,one_pow]
    simp_rw [hs,mul_one,hpn]
  have hloc (z : Z) : entropy (predictiveBatch m post noise z) ≤ m*entropy (predictive post noise z) := by
    have h := batch_subadditive (predictiveBatch m post noise z)
      (fun v => sum_nonneg fun y _ => mul_nonneg (hp z y) (prod_nonneg fun i _ => hn _)) (hb z)
    have eq (i : Fin m) : marginal (predictiveBatch m post noise z) i = predictive post noise z :=
      funext (batch_marginal m post noise hnn z i)
    simpa [eq] using h
  have a1 := sum_le_sum (s := (univ : Finset Z)) (fun z _ => mul_le_mul_of_nonneg_left (hloc z) (ha z))
  have a2 := mul_le_mul_of_nonneg_left (predictive_single a post noise ha han hp hpn hn hnn) (Nat.cast_nonneg m : (0:ℝ)≤m)
  simp_rw [mul_left_comm (a _) (m:ℝ) _, ←mul_sum] at a1
  linarith

/-- Law of the difference of the two conditionally independent posterior draws. -/
noncomputable def posteriorDisplacement (a : Z → ℝ) (post : Z → G → ℝ) (d : G) : ℝ :=
  ∑ z, a z*(∑ y, post z y*post z (d+y))

omit [DecidableEq G] in
/-- The recentered fresh emission is literally the convolution of the
posterior displacement with the original independent noise. -/
theorem reemission_convolution (a : Z→ℝ) (post : Z→G→ℝ) (noise : G→ℝ) (x : G) :
    reemission a post noise x=∑ d, posteriorDisplacement a post d*noise (x-d) := by
  have shift (z : Z) (y : G) :
      (∑ v,post z v*noise (x+y-v))=∑ d,post z (d+y)*noise (x-d) := by
    have h := Equiv.sum_comp (Equiv.addRight y) (fun v=>post z v*noise (x+y-v))
    simpa [add_sub_add_right_eq_sub] using h.symm
  unfold reemission posteriorDisplacement
  rw [Fintype.sum_prod_type]
  simp only [shift,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro y _
  ring

end Posterior
end R3.AdaptiveEntropy
