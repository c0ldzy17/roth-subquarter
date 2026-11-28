import R3.Sifting
import R3.AdaptiveEntropy
import Mathlib.Analysis.MeanInequalities

/-! Finite simultaneous representation sifting for an integer convolution power. -/

open scoped BigOperators
open Finset
namespace R3.RichExtraction

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized convolution of point masses. -/
noncomputable def conv (A B : G → ℝ) (z : G) : ℝ :=
  ∑ x, A x * B (z-x)

noncomputable def leftLens {k : ℕ} (A : G → ℝ) (v : Fin k → G) (x : G) : ℝ :=
  A x * ∏ j, A (x+v j)

noncomputable def rightLens {k : ℕ} (B : G → ℝ) (v : Fin k → G) (y : G) : ℝ :=
  B y * ∏ j, B (y-v j)

noncomputable def mass (A : G → ℝ) : ℝ := ∑ x, A x

noncomputable def normalize (A : G → ℝ) (x : G) : ℝ := A x / mass A

theorem leftLens_nonneg {k : ℕ} {A : G → ℝ} (ha : ∀ x, 0 ≤ A x)
    (v : Fin k → G) (x : G) : 0 ≤ leftLens A v x :=
  mul_nonneg (ha _) (Finset.prod_nonneg fun j _ => ha _)

theorem rightLens_nonneg {k : ℕ} {B : G → ℝ} (hb : ∀ x, 0 ≤ B x)
    (v : Fin k → G) (x : G) : 0 ≤ rightLens B v x :=
  mul_nonneg (hb _) (Finset.prod_nonneg fun j _ => hb _)

private theorem sum_prod_tuple (k : ℕ) (f : G → ℝ) :
    (∑ v : Fin k → G, ∏ j, f (v j)) = (∑ s, f s)^k := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) (s : G) => f s)]
  simp

/-- A pointwise identity with one representation singled out and the other
representations parametrized by their displacements from it. -/
theorem raw_power (k : ℕ) (A B : G → ℝ) (z : G) :
    (∑ v : Fin k → G, conv (leftLens A v) (rightLens B v) z) =
      (conv A B z)^(k+1) := by
  classical
  unfold conv leftLens rightLens
  rw [Finset.sum_comm, pow_succ, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  have e : (∑ s : G, A (x+s) * B ((z-x)-s)) = ∑ y, A y * B (z-y) := by
    simpa [sub_add_eq_sub_sub] using
      (Equiv.sum_comp (Equiv.addLeft x) (fun y => A y * B (z-y)))
  calc
    _ = ∑ v : Fin k → G, (A x * B (z-x)) *
          ∏ j, (A (x+v j) * B ((z-x)-v j)) := by
      apply sum_congr rfl
      intro v _
      rw [Finset.prod_mul_distrib]
      ring
    _ = (A x * B (z-x)) * (∑ s : G, A (x+s) * B ((z-x)-s))^k := by
      rw [← Finset.mul_sum, sum_prod_tuple k (fun s : G => A (x+s) * B ((z-x)-s))]
    _ = _ := by rw [e]; ring

/-- Translation leaves the mass of each factor unchanged. -/
theorem mass_conv (A B : G → ℝ) :
    mass (conv A B) = mass A * mass B := by
  classical
  unfold mass conv
  rw [Finset.sum_comm, Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight x) B

/-- The mass of all unnormalized intersection pairs is exactly the integrated
convolution power. -/
theorem partition_function (k : ℕ) (A B : G → ℝ) :
    (∑ v : Fin k → G, mass (leftLens A v) * mass (rightLens B v)) =
        ∑ z, (conv A B z)^(k+1) := by
  simp_rw [← mass_conv, mass]
  rw [Finset.sum_comm]
  simp_rw [raw_power]

theorem mass_nonneg {A : G → ℝ} (ha : ∀ x, 0 ≤ A x) : 0 ≤ mass A :=
  Finset.sum_nonneg fun x _ => ha x

theorem value_le_mass {A : G → ℝ} (ha : ∀ x, 0 ≤ A x) (x : G) : A x ≤ mass A :=
  Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ x)

theorem mass_times_normalize {A : G → ℝ} (ha : ∀ x, 0 ≤ A x) (x : G) :
    mass A * normalize A x = A x := by
  unfold normalize
  by_cases hz : mass A = 0
  · have hx := value_le_mass ha x
    simpa [hz] using (le_antisymm (by simpa [hz] using hx) (ha x)).symm
  · field_simp

theorem lens_cancellation {A B : G → ℝ} (ha : ∀ i, 0 ≤ A i)
    (hb : ∀ i, 0 ≤ B i) (z : G) :
    (mass A * mass B) * conv (normalize A) (normalize B) z = conv A B z := by
  unfold conv
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = (mass A * normalize A x) * (mass B * normalize B (z-x)) := by ring
    _ = _ := by rw [mass_times_normalize ha, mass_times_normalize hb]

/-- The normalized mixture remains valid for vanishing lenses, since each is
assigned zero weight. -/
theorem power_mixture (k : ℕ) (A B : G → ℝ) (ha : ∀ x, 0 ≤ A x)
    (hb : ∀ x, 0 ≤ B x) (Z : ℝ) (z : G) :
    (∑ v : Fin k → G,
       (mass (leftLens A v) * mass (rightLens B v) / Z) *
        conv (normalize (leftLens A v)) (normalize (rightLens B v)) z) =
       (conv A B z)^(k+1) / Z := by
  rw [← raw_power k A B z, Finset.sum_div]
  apply sum_congr rfl
  intro v _
  rw [div_mul_eq_mul_div, lens_cancellation (leftLens_nonneg ha v) (rightLens_nonneg hb v)]


/-- In particular, for a probability B these unnormalized right lenses
have total mass one when summed over all displacement tuples. -/
theorem right_total (k : ℕ) (B : G → ℝ) :
    (∑ v : Fin k → G, mass (rightLens B v)) = (mass B)^(k+1) := by
  classical
  unfold rightLens mass
  rw [Finset.sum_comm, pow_succ, Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← Finset.mul_sum, sum_prod_tuple k (fun s : G => B (y-s))]
  have e : (∑ s : G, B (y-s)) = ∑ x, B x := Equiv.sum_comp (Equiv.subLeft y) B
  rw [e, mul_comm]

theorem left_mass_le (k : ℕ) (A : G → ℝ) (ha : ∀ x, 0 ≤ A x)
    (ha' : ∀ x, A x ≤ 1) (v : Fin k → G) : mass (leftLens A v) ≤ mass A := by
  unfold mass leftLens
  apply sum_le_sum
  intro x _
  apply mul_le_of_le_one_right (ha _)
  exact Finset.prod_le_one₀ (fun j _ => ha _) (fun j _ => ha' _)

theorem right_point_cap (k : ℕ) {B : G → ℝ} (hb : ∀ x, 0 ≤ B x)
    {U : ℝ} (hU : ∀ x, B x ≤ U) (v : Fin k → G) (y : G) :
    rightLens B v y ≤ U^(k+1) := by
  have hprod : (∏ j : Fin k, B (y-v j)) ≤ ∏ _j : Fin k, U :=
    Finset.prod_le_prod₀ (fun j _ => hb _) (fun j _ => hU _)
  rw [pow_succ, mul_comm]
  simpa [rightLens] using
    mul_le_mul (hU y) hprod (Finset.prod_nonneg (fun j _ => hb _)) ((hb y).trans (hU y))

noncomputable def lensWeight {k : ℕ} (A B : G → ℝ) (Z : ℝ) (v : Fin k → G) : ℝ :=
  mass (leftLens A v) * mass (rightLens B v) / Z

private theorem cancel_le {a b c D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hD : 0 < D) :
    (a*b/D) * (c/a) ≤ (b*c)/D := by
  by_cases hh : a = 0
  · simp [hh]; positivity
  · apply le_of_eq
    field_simp

/-- Cancellation bound for the reciprocal inner lens mass. -/
theorem first_cost (k : ℕ) (A B : G → ℝ) (ha : ∀ x, 0 ≤ A x) (hb : ∀ x, 0 ≤ B x)
    (Z W : ℝ) (hZ : 0 < Z) (hW : 0 ≤ W) :
    (∑ v : Fin k → G, lensWeight A B Z v * (W / mass (leftLens A v))) ≤
       (mass B)^(k+1) * W / Z := by
  calc
    _ ≤ ∑ v : Fin k → G, mass (rightLens B v) * W / Z := by
      apply sum_le_sum
      intro v _
      exact cancel_le (mass_nonneg (leftLens_nonneg ha v))
        (mass_nonneg (rightLens_nonneg hb v)) hW hZ
    _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul, right_total]

/-- Cancellation bound for the outer mass-times-cap cost.  K is the
indicator of an enlarged support. Its simultaneous translated intersection
majorizes the size of the enlarged outer lens. -/
theorem second_cost (k : ℕ) (A B K : G → ℝ) (ha : ∀ x, 0 ≤ A x)
    (ha' : ∀ x, A x ≤ 1) (hb : ∀ x, 0 ≤ B x) (hK : ∀ x, 0 ≤ K x)
    (Z U : ℝ) (hZ : 0 < Z) (hU : 0 ≤ U) :
    (∑ v : Fin k → G, lensWeight A B Z v *
      (mass (rightLens K v) * U^(k+1) / mass (rightLens B v))) ≤
       mass A * ((mass K)^(k+1) * U^(k+1)) / Z := by
  calc
    _ ≤ ∑ v : Fin k → G, mass A * (mass (rightLens K v) * U^(k+1)) / Z := by
      apply sum_le_sum
      intro v _
      unfold lensWeight
      rw [mul_comm (mass (leftLens A v)) (mass (rightLens B v))]
      refine (cancel_le (mass_nonneg (rightLens_nonneg hb v))
        (mass_nonneg (leftLens_nonneg ha v)) (mul_nonneg
          (mass_nonneg (rightLens_nonneg hK v)) (pow_nonneg hU _)) hZ).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (left_mass_le k A ha ha' v)
        (mul_nonneg (mass_nonneg (rightLens_nonneg hK v)) (pow_nonneg hU _))) hZ.le
    _ = _ := by rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, right_total]


/-- A high level carries half of an integer moment when its scalar threshold
has the stated relation to the first and higher moments. -/
theorem high_level (k : ℕ) (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (t : ℝ) (ht : 0 ≤ t)
    (hm : mass p * t^k ≤ (∑ z, (p z)^(k+1))/2) :
    (∑ z, (p z)^(k+1))/2 ≤ ∑ z, if t ≤ p z then (p z)^(k+1) else 0 := by
  classical
  have hpoint (z : G) : (p z)^(k+1) ≤
      (if t ≤ p z then (p z)^(k+1) else 0) + p z * t^k := by
    split_ifs with h
    · linarith [mul_nonneg (hp z) (pow_nonneg ht k)]
    · rw [zero_add, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp z) (le_of_not_ge h) k) (hp z)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h
  change (∑ i, p i) * t^k ≤ _ at hm
  linarith

/-- With two mean cost bounds and a half-hit, the same positive-weight
index attains a quarter-hit and both costs are bounded simultaneously. -/
theorem select_hit {I : Type*} [Fintype I] (w h u v : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, h i ≤ 1) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hm : ∑ i, w i = 1) (hit : 1/2 ≤ ∑ i, w i * h i)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (uMean : ∑ i, w i * u i ≤ U) (vMean : ∑ i, w i * v i ≤ V) :
    ∃ i, 0 < w i ∧ 1/4 ≤ h i ∧ u i ≤ 16*U ∧ v i ≤ 16*V := by
  classical
  by_contra! H
  have hp (i : I) : w i * h i ≤ w i *
      (1/4 + u i/(16*U) + v i/(16*V)) := by
    by_cases hz : w i = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have hp' := (hw i).lt_of_ne' hz
    have a := div_nonneg (hu i) (by positivity : 0 ≤ 16*U)
    have b := div_nonneg (hv i) (by positivity : 0 ≤ 16*V)
    by_cases h1 : 1/4 ≤ h i
    · by_cases h2 : u i ≤ 16*U
      · have h3 := H i hp' h1 h2
        have hi : 1 < v i/(16*V) := (one_lt_div (by positivity)).2 h3
        linarith [hh i]
      · have hi : 1 < u i/(16*U) := (one_lt_div (by positivity)).2 (lt_of_not_ge h2)
        linarith [hh i]
    · linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  simp_rw [mul_add, mul_div_assoc', Finset.sum_add_distrib] at hs
  simp only [mul_one] at hs
  rw [← Finset.sum_div, hm, ← Finset.sum_div, ← Finset.sum_div] at hs
  have h1 : (∑ i, w i * u i)/(16*U) ≤ 1/16 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have h2 : (∑ i, w i * v i)/(16*V) ≤ 1/16 := (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith

/-- Lower bound for the cardinality of a level set under a capped
probability witness.  This applies after a smoothed lens has detected F. -/
theorem large_test (p f : G → ℝ) (hp : ∀ x, 0 ≤ p x) (hm : mass p = 1)
    (U B h : ℝ) (hU : 0 ≤ U) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (pcap : ∀ x, p x ≤ U) (fcap : ∀ x, f x ≤ B)
    (avg : 2*h ≤ ∑ x, p x * f x) :
    h ≤ (((Finset.univ.filter (fun x => h ≤ f x)).card : ℝ) * U) * B := by
  classical
  let F := Finset.univ.filter (fun x => h ≤ f x)
  have hp' (x : G) : p x * f x ≤ p x * h + (if h ≤ f x then U*B else 0) := by
    split_ifs with H
    · exact (mul_le_mul (pcap x) (fcap x) (hh.trans H) hU).trans
        (le_add_of_nonneg_left (mul_nonneg (hp x) hh))
    · simpa using mul_le_mul_of_nonneg_left (le_of_not_ge H) (hp x)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp' x)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at he
  change (∑ x, p x) = 1 at hm
  rw [hm, one_mul] at he
  rw [← Finset.sum_filter] at he
  simp only [Finset.sum_const, nsmul_eq_mul] at he
  linarith [mul_assoc ((Finset.univ.filter (fun x => h ≤ f x)).card : ℝ) U B]


noncomputable def mask (S : Finset G) (x : G) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

theorem mask_nonneg (S : Finset G) (x : G) : 0 ≤ mask S x := by
  classical
  unfold mask; split_ifs <;> norm_num

theorem mask_le_one (S : Finset G) (x : G) : mask S x ≤ 1 := by
  classical
  unfold mask; split_ifs <;> norm_num

theorem mass_mask (S : Finset G) : mass (mask S) = (S.card : ℝ) := by
  classical
  unfold mass mask
  rw [← Finset.sum_filter]
  simp

private theorem prod_pos_factor {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : 0 < ∏ i, f i) (j : Fin k) : 0 < f j := by
  by_contra! hh
  have hz := le_antisymm hh (hf j)
  have hzero : (∏ i, f i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
  linarith

/-- Size of the expanded positive support of the normalized outer lens.
Here K can in particular be the Minkowski sum of supp(B) and D. -/
theorem enlarged_support (k : ℕ) (B : G → ℝ) (hb : ∀ x, 0 ≤ B x)
    (D K : Finset G) (hK : ∀ x d, 0 < B x → d ∈ D → x+d ∈ K)
    (v : Fin k → G) :
    let E := Finset.univ.filter (fun x => ∃ d ∈ D, 0 < normalize (rightLens B v) (x-d))
    (E.card : ℝ) ≤ mass (rightLens (mask K) v) := by
  classical
  dsimp only
  let E := Finset.univ.filter (fun x => ∃ d ∈ D, 0 < normalize (rightLens B v) (x-d))
  change (E.card : ℝ) ≤ _
  rw [← mass_mask E]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : x ∈ E
  · obtain ⟨d, hd, hh⟩ := (Finset.mem_filter.mp h).2
    have hR : 0 < rightLens B v (x-d) := by
      by_contra! h0
      have hz := le_antisymm h0 (rightLens_nonneg hb v (x-d))
      simp [normalize, hz] at hh
    have h0 : 0 < B (x-d) := by
      by_contra! hz
      have he := le_antisymm hz (hb (x-d))
      simp [rightLens, he] at hR
    have h1 : 0 < ∏ j, B ((x-d)-v j) := pos_of_mul_pos_right hR h0.le
    have hx : x ∈ K := by simpa using hK (x-d) d h0 hd
    have hv (j : Fin k) : x-v j ∈ K := by
      have hp := prod_pos_factor (fun j => B ((x-d)-v j)) (fun _ => hb _) h1 j
      have hq := hK ((x-d)-v j) d hp hd
      convert hq using 1 <;> abel
    simp [mask, h, rightLens, hx, hv]
  · simpa [mask, h] using rightLens_nonneg (mask_nonneg K) v x

theorem normalized_right_cap (k : ℕ) (B : G → ℝ) (hb : ∀ x, 0 ≤ B x)
    (U : ℝ) (hU : ∀ x, B x ≤ U) (v : Fin k → G) (x : G) :
    normalize (rightLens B v) x ≤ U^(k+1) / mass (rightLens B v) :=
  div_le_div_of_nonneg_right (right_point_cap k hb hU v x)
    (mass_nonneg (rightLens_nonneg hb v))

noncomputable def hit (F : Finset G) (f : G → ℝ) : ℝ := ∑ x ∈ F, f x

theorem conv_nonneg {A B : G → ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x)
    (z : G) : 0 ≤ conv A B z := Finset.sum_nonneg fun x _ => mul_nonneg (hA _) (hB _)

theorem norm_nonneg {A : G → ℝ} (hA : ∀ x, 0 ≤ A x) (x : G) : 0 ≤ normalize A x :=
  div_nonneg (hA x) (mass_nonneg hA)

theorem norm_mass_le_one {A : G → ℝ} (hA : ∀ x, 0 ≤ A x) : mass (normalize A) ≤ 1 := by
  change (∑ x, A x / mass A) ≤ 1
  rw [← Finset.sum_div]
  change mass A / mass A ≤ 1
  by_cases h : mass A = 0 <;> simp [h]

theorem hit_normalized_le_one {A B : G → ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x)
    (F : Finset G) : hit F (conv (normalize A) (normalize B)) ≤ 1 := by
  have h : hit F (conv (normalize A) (normalize B)) ≤ mass (conv (normalize A) (normalize B)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ =>
      conv_nonneg (norm_nonneg hA) (norm_nonneg hB) x)
  rw [mass_conv] at h
  exact h.trans ((mul_le_mul (norm_mass_le_one hA) (norm_mass_le_one hB)
    (mass_nonneg (norm_nonneg hB)) (by norm_num)).trans_eq (one_mul _))

/-- A test retaining half of a convolution power has a quarter-hit on one
simultaneous pair of lenses. Both costs are bounded on that very pair. -/
theorem rich_vector (k : ℕ) (T K F : Finset G) (B : G → ℝ) (hb : ∀ x, 0 ≤ B x)
    (hprob : mass B = 1) (W U Z : ℝ) (hW : 0 < W) (hU : 0 < U) (hZ : 0 < Z)
    (hT : T.Nonempty) (hK : K.Nonempty)
    (hpart : Z = ∑ z, (conv (mask T) B z)^(k+1))
    (hF : 1/2 ≤ ∑ z ∈ F, (conv (mask T) B z)^(k+1)/Z) :
    ∃ v : Fin k → G, 0 < lensWeight (mask T) B Z v ∧
      1/4 ≤ hit F (conv (normalize (leftLens (mask T) v)) (normalize (rightLens B v))) ∧
      W / mass (leftLens (mask T) v) ≤ 16*(W/Z) ∧
      mass (rightLens (mask K) v) * U^(k+1) / mass (rightLens B v) ≤
        16*((T.card : ℝ) * ((K.card : ℝ)^(k+1) * U^(k+1)) / Z) := by
  classical
  let w := lensWeight (k := k) (mask T) B Z
  have hw (v) : 0 ≤ w v := div_nonneg (mul_nonneg (mass_nonneg (leftLens_nonneg
    (mask_nonneg T) v)) (mass_nonneg (rightLens_nonneg hb v))) hZ.le
  have hm : ∑ v, w v = 1 := by
    change (∑ v : Fin k → G, _ / Z) = 1
    rw [← Finset.sum_div, partition_function, ← hpart, div_self hZ.ne']
  have hh : 1/2 ≤ ∑ v, w v * hit F (conv (normalize (leftLens (mask T) v))
        (normalize (rightLens B v))) := by
    unfold hit
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    change 1/2 ≤ ∑ z ∈ F, ∑ v : Fin k → G,
      (_ * _ / Z) * conv (normalize (leftLens (mask T) v)) (normalize (rightLens B v)) z
    simp_rw [power_mixture k (mask T) B (mask_nonneg T) hb]
    exact hF
  have hcost1 := first_cost k (mask T) B (mask_nonneg T) hb Z W hZ hW.le
  rw [hprob, one_pow, one_mul] at hcost1
  have hcost2 := second_cost k (mask T) B (mask K) (mask_nonneg T) (mask_le_one T)
    hb (mask_nonneg K) Z U hZ hU.le
  rw [mass_mask, mass_mask] at hcost2
  have ht0 : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hk0 : 0 < (K.card : ℝ) := by exact_mod_cast hK.card_pos
  exact select_hit w _ _ _ hw (fun v => hit_normalized_le_one
    (leftLens_nonneg (mask_nonneg T) v) (rightLens_nonneg hb v) F)
    (fun v => div_nonneg hW.le (mass_nonneg (leftLens_nonneg (mask_nonneg T) v)))
    (fun v => div_nonneg (mul_nonneg (mass_nonneg (rightLens_nonneg (mask_nonneg K) v))
      (pow_nonneg hU.le _)) (mass_nonneg (rightLens_nonneg hb v)))
    hm hh (by positivity) (by positivity) hcost1 hcost2


/-- Testing a convolution on a bounded function uses independent draws
from the two unnormalized factors. -/
theorem sum_conv_mul (A B f : G → ℝ) :
    (∑ z, conv A B z * f z) = ∑ x, ∑ y, A x * B y * f (x+y) := by
  classical
  unfold conv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  have he := Equiv.sum_comp (Equiv.addLeft x) (fun z => A x * B (z-x) * f z)
  simpa using he.symm

theorem conv_assoc (A B C : G → ℝ) : conv (conv A B) C = conv A (conv B C) := by
  funext z
  change (∑ x, conv A B x * C (z-x)) = _
  rw [sum_conv_mul]
  unfold conv
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp [sub_add_eq_sub_sub, mul_assoc]

theorem conv_comm (A B : G → ℝ) : conv A B = conv B A := by
  funext z
  have he := Equiv.sum_comp (Equiv.subLeft z) (fun y => A y * B (z-y))
  simpa [conv, mul_comm] using he.symm

def reflect (B : G → ℝ) (z : G) : ℝ := B (-z)

theorem mass_reflect (B : G → ℝ) : mass (reflect B) = mass B :=
  Equiv.sum_comp (Equiv.neg G) B

theorem reflected_test (A B f : G → ℝ) :
    (∑ z, conv A B z * f z) = ∑ z, A z * conv (reflect B) f z := by
  rw [sum_conv_mul]
  unfold conv reflect
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  have he := Equiv.sum_comp (Equiv.neg G) (fun z => A x * (B (-z) * f (x-z)))
  simpa [mul_assoc, sub_neg_eq_add] using he

/-- Swapping the two right factors in opposite directions retains the
same tested mass. The averaging kernel K is symmetric. -/
theorem move_test (A B P K : G → ℝ) (hK : reflect K = K) :
    (∑ z, conv P (reflect B) z * conv A K z) = ∑ z, conv P K z * conv A B z := by
  have e (R S : G → ℝ) :
      (∑ z, R z * conv A S z) = ∑ z, conv R (reflect S) z * A z := by
    have hr := reflected_test R (reflect S) A
    have hs : reflect (reflect S) = S := by funext x; simp [reflect]
    simpa [hs, conv_comm S A] using hr.symm
  rw [e, e, hK, conv_assoc, conv_assoc, conv_comm (reflect B) K]

theorem cap_conv (A B : G → ℝ) (U : ℝ) (hA : ∀ x, A x ≤ U)
    (hB : ∀ x, 0 ≤ B x) (hm : mass B = 1) (z : G) : conv A B z ≤ U := by
  change (∑ x, A x * B (z-x)) ≤ U
  calc
    _ ≤ ∑ x, U * B (z-x) := by
      apply sum_le_sum; intro x _
      exact mul_le_mul_of_nonneg_right (hA _) (hB _)
    _ = U * mass B := by
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.subLeft z) B
    _ = U := by rw [hm, mul_one]

theorem normalize_mass {A : G → ℝ} (h : 0 < mass A) : mass (normalize A) = 1 := by
  change (∑ x, A x / mass A) = 1
  rw [← Finset.sum_div]
  exact div_self h.ne'

/-- The terminal lower bound for the smoothed level set, receiving from
the adaptive analysis only the stated fixed positive hit and symmetric
averaging law. All other assertions concern explicit point masses. -/
theorem smoothed_large_test (A B P K : G → ℝ) (F : Finset G)
    (a0 : ∀ x, 0 ≤ A x) (b0 : ∀ x, 0 ≤ B x) (p0 : ∀ x, 0 ≤ P x) (k0 : ∀ x, 0 ≤ K x)
    (bm : mass B = 1) (pm : mass P = 1) (km : mass K = 1)
    (symmK : reflect K = K) (W U C t : ℝ) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (pCap : ∀ x, P x ≤ U) (aCap : ∀ x, W*A x ≤ C)
    (test : ∀ x ∈ F, t ≤ W * conv A B x)
    (transferHit : 1/8 ≤ hit F (conv P K)) :
    t/16 ≤ (((Finset.univ.filter (fun x => t/16 ≤ W * conv A K x)).card : ℝ) * U) * C := by
  classical
  let Y := conv P (reflect B)
  have y0 : ∀ x, 0 ≤ Y x := conv_nonneg p0 (fun x => b0 (-x))
  have ym : mass Y = 1 := by change mass (conv P (reflect B)) = 1; rw [mass_conv, pm, mass_reflect, bm, mul_one]
  have yCap (x : G) : Y x ≤ U :=
    cap_conv P (reflect B) U pCap (fun z => b0 (-z)) ((mass_reflect B).trans bm) x
  have pred (x : G) : W * conv A K x ≤ C := by
    have e : W * conv A K x = conv (fun z => W * A z) K x := by
      unfold conv; rw [Finset.mul_sum]; simp_rw [mul_assoc]
    rw [e]
    exact cap_conv _ _ C aCap k0 km x
  have testmass : t/8 ≤ ∑ x, conv P K x * (W * conv A B x) := calc
    t/8 = (1/8) * t := by ring
    _ ≤ hit F (conv P K) * t := mul_le_mul_of_nonneg_right transferHit ht
    _ ≤ ∑ x ∈ F, conv P K x * (W * conv A B x) := by
      unfold hit; rw [Finset.sum_mul]
      apply sum_le_sum; intro x hx
      exact mul_le_mul_of_nonneg_left (test x hx) (conv_nonneg p0 k0 x)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => mul_nonneg (conv_nonneg p0 k0 x) (mul_nonneg hW (conv_nonneg a0 b0 x)))
  have e : (∑ x, Y x * (W * conv A K x)) = ∑ x, conv P K x * (W * conv A B x) := by
    simp_rw [mul_left_comm _ W, ← Finset.mul_sum]
    exact congrArg (W * ·) (move_test A B P K symmK)
  apply large_test Y (fun x => W * conv A K x) y0 ym U C (t/16) hU hC (by positivity) yCap pred
  rw [e]
  linarith


/-- Every selected positive-weight vector defines two genuine probability
laws, including when other vectors have null intersections. -/
theorem positive_lens_masses (k : ℕ) (A B : G → ℝ) (ha : ∀ z, 0 ≤ A z) (hb : ∀ z, 0 ≤ B z)
    (Z : ℝ) (hZ : 0 < Z) (v : Fin k → G) (hw : 0 < lensWeight A B Z v) :
    0 < mass (leftLens A v) ∧ 0 < mass (rightLens B v) := by
  have hL := mass_nonneg (leftLens_nonneg ha v)
  have hR := mass_nonneg (rightLens_nonneg hb v)
  constructor
  · by_contra! h
    have hh := le_antisymm h hL
    simp [lensWeight, hh] at hw
  · by_contra! h
    have hh := le_antisymm h hR
    simp [lensWeight, hh] at hw

/-- Explicit unnormalized version of terminal extraction, with the analytic
smoothing step as the sole external operation. The predicate on its kernel
can carry the rank, radius and window conclusions of the analytic theorem.
In the manuscript k=r-1 and t=|T| exp(A_r)/(2W). -/
theorem terminal_extraction (k : ℕ) (T N : Finset G) (B : G → ℝ)
    (hT : T.Nonempty) (hN : N.Nonempty) (hb : ∀ x, 0 ≤ B x) (bm : mass B = 1)
    (Z U t : ℝ) (hZ : 0 < Z) (hU : 0 < U) (ht : 0 ≤ t)
    (hpart : Z = ∑ z, (conv (mask T) B z)^(k+1))
    (htail : (T.card : ℝ)*t^k ≤ Z/2) (structureOn : (G → ℝ) → Prop)
    (sampler :
      ∀ v : Fin k → G, 0 < lensWeight (mask T) B Z v →
        let F := Finset.univ.filter (fun z => t ≤ conv (mask T) B z)
        1/4 ≤ hit F (conv (normalize (leftLens (mask T) v)) (normalize (rightLens B v))) →
        1 / mass (leftLens (mask T) v) ≤ 16*(1/Z) →
        mass (rightLens (mask N) v) * U^(k+1) / mass (rightLens B v) ≤
          16*((T.card : ℝ) * ((N.card : ℝ)^(k+1) * U^(k+1)) / Z) →
        ∃ K ω : G → ℝ, structureOn K ∧ (∀ x, 0 ≤ K x) ∧ mass K = 1 ∧ reflect K = K ∧
          (∀ x, 0 ≤ ω x) ∧ mass ω = 1 ∧ 1/8 ≤ hit F
            (conv (conv (normalize (leftLens (mask T) v))
              (conv (normalize (rightLens B v)) ω)) K)) :
    ∃ K : G → ℝ, structureOn K ∧
      Z*t/256 ≤ ((Finset.univ.filter (fun x => t/16 ≤ conv (mask T) K x)).card : ℝ) := by
  classical
  let F := Finset.univ.filter (fun z => t ≤ conv (mask T) B z)
  have htail' : mass (conv (mask T) B) * t^k ≤ (∑ z, (conv (mask T) B z)^(k+1))/2 := by
    rw [mass_conv, bm, mul_one, mass_mask, ← hpart]
    exact htail
  have hh := high_level k (conv (mask T) B) (conv_nonneg (mask_nonneg T) hb) t ht htail'
  rw [← hpart, ← Finset.sum_filter] at hh
  have hF : 1/2 ≤ ∑ z ∈ F, (conv (mask T) B z)^(k+1)/Z := by
    rw [← Finset.sum_div]
    apply (le_div_iff₀ hZ).2
    change _ ≤ ∑ z ∈ Finset.univ.filter _, _
    linarith
  obtain ⟨v, hw, hitv, c1, c2⟩ :=
    rich_vector k T N F B hb bm 1 U Z (by norm_num) hU hZ hT hN hpart hF
  obtain ⟨K, ω, hStruct, k0, km, ksym, o0, om, path⟩ := sampler v hw hitv c1 c2
  obtain ⟨hl,hr⟩ := positive_lens_masses k (mask T) B (mask_nonneg T) hb Z hZ v hw
  let L := normalize (leftLens (mask T) v)
  let H := conv (normalize (rightLens B v)) ω
  let P := conv L H
  have l0 : ∀ x, 0 ≤ L x := norm_nonneg (leftLens_nonneg (mask_nonneg T) v)
  have h0 : ∀ x, 0 ≤ H x := conv_nonneg (norm_nonneg (rightLens_nonneg hb v)) o0
  have hm : mass H = 1 := by change mass (conv _ ω) = 1; rw [mass_conv, normalize_mass hr, om, mul_one]
  have pm : mass P = 1 := by
    change mass (conv (normalize (leftLens (mask T) v)) H) = 1
    rw [mass_conv, normalize_mass hl, hm, mul_one]
  let m := mass (leftLens (mask T) v)
  have hcap (x : G) : L x ≤ 1/m := by
    apply div_le_div_of_nonneg_right _ hl.le
    unfold leftLens
    have hprod : (∏ j, mask T (x+v j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => mask_nonneg T _) (fun _ _ => mask_le_one T _)
    exact (mul_le_of_le_one_right (mask_nonneg T x) hprod).trans (mask_le_one T x)
  have out := smoothed_large_test (mask T) B P K F (mask_nonneg T) hb (conv_nonneg l0 h0) k0
    bm pm km ksym 1 (1/m) 1 t (by norm_num) (div_nonneg zero_le_one hl.le) (by norm_num)
    ht (cap_conv L H (1/m) hcap h0 hm) (fun x => by simpa using mask_le_one T x)
    (fun x hx => by simpa using (Finset.mem_filter.mp hx).2) path
  simp only [one_mul, mul_one] at out
  have hmpos : 0 < m := hl
  have hc1 : 1/m ≤ 16*(1/Z) := c1
  have hmZ : Z/16 ≤ m := by
    rw [div_le_iff₀ hmpos] at hc1
    field_simp [hZ.ne'] at hc1
    linarith
  refine ⟨K, hStruct, ?_⟩
  let cardR : ℝ := ((Finset.univ.filter (fun x => t/16 ≤ conv (mask T) K x)).card : ℝ)
  change t/16 ≤ cardR * (1/m) at out
  change Z*t/256 ≤ cardR
  have hout : t/16*m ≤ cardR := by
    rw [← div_eq_mul_one_div] at out
    exact (le_div_iff₀ hmpos).1 out
  nlinarith [mul_le_mul_of_nonneg_right hmZ ht]


theorem normalize_left_conv (A B : G → ℝ) (z : G) :
    conv (normalize A) B z = conv A B z / mass A := by
  unfold conv normalize
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  ring

/-- Translation from the raw partition function to the manuscript's
moment with wide-window normalization W. -/
theorem moment_normalization (k : ℕ) (T : Finset G) (B : G → ℝ) {W : ℝ} (hW : 0 < W) :
    (∑ z, (W * conv (normalize (mask T)) B z)^(k+1)) / W =
      (∑ z, (conv (mask T) B z)^(k+1)) * W^k / (T.card : ℝ)^(k+1) := by
  classical
  simp_rw [normalize_left_conv, mass_mask, mul_div_assoc', div_pow, mul_pow]
  rw [← Finset.sum_div, ← Finset.mul_sum, pow_succ W]
  field_simp [hW.ne']
  <;> ring

/-- Hölder on the actual support gives the moment floor needed for the
sift whenever that support has cardinality O(W). -/
theorem support_moment_floor (k : ℕ) (S : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hS : ∀ x ∉ S, f x = 0) :
    (mass f)^(k+1) ≤ (S.card : ℝ)^k * ∑ z, (f z)^(k+1) := by
  classical
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := f) (p := ((k+1 : ℕ) : ℝ)) S
    (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))) (fun z _ => hf z)
  have he : (((k+1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  simp_rw [he, Real.rpow_natCast] at h
  have e₁ : (∑ z ∈ S, f z) = mass f :=
    Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hS z hz)
  have e₂ : (∑ z ∈ S, (f z)^(k+1)) = ∑ z, (f z)^(k+1) :=
    Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by simp [hS z hz])
  simpa [e₁, e₂] using h

theorem moment_floor (k : ℕ) (T S : Finset G) (B : G → ℝ)
    (hT : T.Nonempty) (hb : ∀ x, 0 ≤ B x) (bm : mass B = 1)
    (hS : ∀ x ∉ S, conv (mask T) B x = 0) {W M C : ℝ}
    (wPos : 0 < W) (cPos : 0 < C) (size : (S.card : ℝ) ≤ C*W)
    (hM : M = (∑ z, (W * conv (normalize (mask T)) B z)^(k+1)) / W) :
    1 ≤ C^k * M := by
  have mt : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  let Z := ∑ z, (conv (mask T) B z)^(k+1)
  have j := support_moment_floor k S (conv (mask T) B) (conv_nonneg (mask_nonneg T) hb) hS
  rw [mass_conv, bm, mul_one, mass_mask] at j
  have hz : 0 ≤ Z := Finset.sum_nonneg (fun z _ => pow_nonneg (conv_nonneg (mask_nonneg T) hb z) _)
  have qs := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ S.card) size k) hz)
  change (T.card : ℝ)^(k+1) ≤ (S.card : ℝ)^k * Z at j
  have h' := j.trans qs
  rw [mul_pow] at h'
  rw [hM, moment_normalization k T B wPos]
  change 1 ≤ C^k * (Z * W^k / (T.card : ℝ)^(k+1))
  rw [mul_div_assoc', le_div_iff₀ (pow_pos mt _), one_mul]
  nlinarith [h']

/-- The positive canonical level t in the unnormalized lemma.
Its hypothesis is verified directly from the moment identity. -/
theorem canonical_tail (k : ℕ) (hk : 1 ≤ k) {m W Z M : ℝ}
    (hm : 0 < m) (hW : 0 < W) (hZ : 0 < Z)
    (hM : M = Z * W^k / m^(k+1)) :
    m*(m*Real.exp (Real.log M/(k:ℝ))/(2*W))^k ≤ Z/2 := by
  have hMr : 0 < M := by rw [hM]; positivity
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have e : (Real.exp (Real.log M/(k:ℝ)))^k = M := by
    have hx : (k : ℝ)*(Real.log M/(k:ℝ)) = Real.log M := by field_simp
    rw [← Real.exp_nat_mul, hx, Real.exp_log hMr]
  have ht : (2:ℝ) ≤ (2:ℝ)^k := by
    simpa using (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hk)
  have ident : m*(m*Real.exp (Real.log M/(k:ℝ))/(2*W))^k = Z/(2:ℝ)^k := by
    rw [div_pow, mul_pow, mul_pow, e, hM, pow_succ m]
    field_simp [hm.ne', hW.ne']
    <;> ring
  rw [ident]
  exact div_le_div_of_nonneg_left hZ.le (by norm_num) ht


/-- The paper's level after switching back to normalized point masses. -/
theorem canonical_level_iff (k : ℕ) (T : Finset G) (K : G → ℝ) (hT : T.Nonempty)
    {W M : ℝ} (hW : 0 < W) (x : G) :
    ((T.card : ℝ)*Real.exp (Real.log M/(k:ℝ))/(2*W))/16 ≤ conv (mask T) K x ↔
    Real.exp (Real.log M/(k:ℝ))/32 ≤ W*conv (normalize (mask T)) K x := by
  have mt : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  rw [normalize_left_conv, mass_mask, mul_div_assoc', le_div_iff₀ mt, div_le_iff₀ (by norm_num),
    div_le_iff₀ (by positivity : 0 < 2*W), div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  constructor <;> intro h <;> nlinarith

/-- Explicit lower bound for the size of the output level, when the
original convolution support has at most CW elements. -/
theorem canonical_size (k : ℕ) (hk : 1 ≤ k) {m W Z M C R : ℝ}
    (hm : 0 < m) (hW : 0 < W) (hZ : 0 < Z) (hC : 0 < C)
    (hM : M = Z * W^k / m^(k+1)) (floor : 1 ≤ C^k * M)
    (extracted : Z * (m*Real.exp (Real.log M/(k:ℝ))/(2*W)) / 256 ≤ R) :
    W * (m/W)^(k+2) / (512*C^(k+1)) ≤ R := by
  let θ := Real.exp (Real.log M/(k:ℝ))
  have ht : 0 < θ := Real.exp_pos _
  have hMr : 0 < M := by rw [hM]; positivity
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have eqpow : θ^k = M := by
    have hx : (k : ℝ)*(Real.log M/(k:ℝ)) = Real.log M := by field_simp
    change (Real.exp _)^k = _
    rw [← Real.exp_nat_mul, hx, Real.exp_log hMr]
  have hθ : 1 ≤ C*θ := by
    by_contra! H
    have hh := pow_lt_one₀ (mul_nonneg hC.le ht.le) H (by omega : k ≠ 0)
    rw [mul_pow, eqpow] at hh
    linarith
  have hprod := mul_le_mul floor hθ (by norm_num) (by positivity : 0 ≤ C^k*M)
  simp only [one_mul] at hprod
  have hlow : (C^(k+1))⁻¹ ≤ M*θ := by
    rw [inv_le_iff_one_le_mul₀ (pow_pos hC _)]
    rw [pow_succ]
    nlinarith only [hprod]
  have identity : Z * (m*θ/(2*W)) / 256 = W*(m/W)^(k+2)/512 * (M*θ) := by
    rw [hM, div_pow]
    rw [show k+2 = (k+1)+1 by omega, pow_succ m (k+1), pow_succ W (k+1), pow_succ W k]
    field_simp [hm.ne', hW.ne']
    <;> ring
  change Z * (m*θ/(2*W)) / 256 ≤ R at extracted
  rw [identity] at extracted
  have fin := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ W*(m/W)^(k+2)/512)
  convert fin.trans extracted using 1 <;> ring


/-- Entropy budget directly from the pointwise cap of a probability law. -/
theorem entropy_lower_of_cap (p : G → ℝ) (h0 : ∀ x, 0 ≤ p x) (hm : mass p = 1)
    {U : ℝ} (hU : 0 < U) (cap : ∀ x, p x ≤ U) :
    -Real.log U ≤ R3.AdaptiveEntropy.entropy p := by
  apply neg_le_neg
  change (∑ x, p x * Real.log (p x)) ≤ _
  calc
    _ ≤ ∑ x, p x * Real.log U := by
      apply sum_le_sum
      intro x _
      by_cases hz : p x = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log ((h0 x).lt_of_ne' hz) (cap x)) (h0 x)
    _ = Real.log U := by rw [← Finset.sum_mul]; change mass p * _ = _; rw [hm, one_mul]

/-- The selected outer cost controls the actual Shannon budget, including
the cardinality of the expanded support of the normalized intersection. -/
theorem outer_entropy_budget (k : ℕ) (B : G → ℝ) (hb : ∀ x, 0 ≤ B x)
    (D K : Finset G) (hK : ∀ x d, 0 < B x → d ∈ D → x+d ∈ K)
    (v : Fin k → G) {U H : ℝ} (hU : 0 < U) (hU' : ∀ x, B x ≤ U)
    (hr : 0 < mass (rightLens B v))
    (cap : mass (rightLens (mask K) v) * U^(k+1) / mass (rightLens B v) ≤ H) :
    let E := Finset.univ.filter (fun x => ∃ d ∈ D, 0 < normalize (rightLens B v) (x-d))
    E.Nonempty → Real.log (E.card : ℝ) - R3.AdaptiveEntropy.entropy (normalize (rightLens B v))
      ≤ Real.log H := by
  classical
  dsimp only
  let E := Finset.univ.filter (fun x => ∃ d ∈ D, 0 < normalize (rightLens B v) (x-d))
  change E.Nonempty → Real.log (E.card : ℝ) - _ ≤ _
  intro hE
  have he : 0 < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  let u := U^(k+1) / mass (rightLens B v)
  have hu : 0 < u := div_pos (pow_pos hU _) hr
  have en := entropy_lower_of_cap (normalize (rightLens B v))
    (norm_nonneg (rightLens_nonneg hb v)) (normalize_mass hr) hu
    (normalized_right_cap k B hb U hU' v)
  have hsize : (E.card : ℝ) ≤ mass (rightLens (mask K) v) := enlarged_support k B hb D K hK v
  have hh : (E.card : ℝ)*u ≤ H := (mul_le_mul_of_nonneg_right hsize hu.le).trans
    (by simpa only [u, mul_div_assoc'] using cap)
  have logcap := Real.log_le_log (mul_pos he hu) hh
  rw [Real.log_mul he.ne' hu.ne'] at logcap
  linarith

theorem inner_entropy_budget (k : ℕ) (T : Finset G) (v : Fin k → G)
    (hl : 0 < mass (leftLens (mask T) v)) (E H : ℝ) (hE : 0 < E)
    (cap : E / mass (leftLens (mask T) v) ≤ H) :
    Real.log E - R3.AdaptiveEntropy.entropy (normalize (leftLens (mask T) v)) ≤ Real.log H := by
  have cap' (x : G) : normalize (leftLens (mask T) v) x ≤ 1/mass (leftLens (mask T) v) := by
    apply div_le_div_of_nonneg_right _ hl.le
    unfold leftLens
    have hprod : (∏ j, mask T (x+v j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => mask_nonneg T _) (fun _ _ => mask_le_one T _)
    exact (mul_le_of_le_one_right (mask_nonneg T x) hprod).trans (mask_le_one T x)
  have en := entropy_lower_of_cap _ (norm_nonneg (leftLens_nonneg (mask_nonneg T) v))
    (normalize_mass hl) (one_div_pos.mpr hl) cap'
  rw [Real.log_div one_ne_zero hl.ne', Real.log_one] at en
  have logcap := Real.log_le_log (div_pos hE hl) cap
  rw [Real.log_div hE.ne' hl.ne'] at logcap
  linarith

/-- Exact log-budget identities behind the asymptotic estimates. Here
N is the cardinality of the enlarged original outer window. -/
theorem selected_cost_logs (k : ℕ) {m W Z M N U : ℝ}
    (hm : 0 < m) (hW : 0 < W) (hZ : 0 < Z) (hN : 0 < N) (hU : 0 < U)
    (hM : M = Z*W^k/m^(k+1)) :
    Real.log (16*W/Z) = Real.log 16 + (k+1:ℝ)*Real.log (W/m) - Real.log M ∧
    Real.log (16*(m*(N^(k+1)*U^(k+1))/Z)) =
      Real.log 16 + (k:ℝ)*Real.log (W/m) + (k+1:ℝ)*Real.log (N*U) - Real.log M := by
  have lM : Real.log M = Real.log Z + (k:ℝ)*Real.log W - ((k:ℝ)+1)*Real.log m := by
    rw [hM, Real.log_div (by positivity) (pow_ne_zero _ hm.ne'),
      Real.log_mul hZ.ne' (pow_ne_zero _ hW.ne'), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [lM, Real.log_div hW.ne' hm.ne', Real.log_mul hN.ne' hU.ne']
  constructor
  · rw [Real.log_div (by positivity) hZ.ne', Real.log_mul (by norm_num) hW.ne']
    ring
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hZ.ne',
      Real.log_mul hm.ne' (by positivity), Real.log_mul (pow_ne_zero _ hN.ne')
      (pow_ne_zero _ hU.ne'), Real.log_pow, Real.log_pow]
    push_cast
    ring

end R3.RichExtraction
