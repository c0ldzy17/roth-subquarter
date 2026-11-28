import R3.Sifting
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Physical-space positivity and odd-moment amplification. These are the
unbalancing estimates used before the first local sift. -/

open scoped BigOperators
open Filter
namespace R3.Unbalancing
variable {X S : Type*} [Fintype X] [Fintype S]

/-- All integer moments of a Gram kernel against coefficients h(x)h(y)
are nonnegative, including when h and the kernel entries take both signs. -/
theorem gram_moment (h : X → ℝ) (a : X → S → ℝ) (p : ℕ) :
    0 ≤ ∑ x, ∑ y, (h x*h y)*(∑ s, a x s * a y s)^p := by
  rw [← R3.Sifting.tuple_tilt p a a (fun x y => h x*h y)]
  apply Finset.sum_nonneg
  intro t _
  have fac : (∑ x, ∑ y, h x*h y*(∏ i, a x (t i))*(∏ i, a y (t i))) =
      (∑ x, h x*∏ i, a x (t i))^2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [fac]
  positivity

/-- At an odd order, at least half the absolute moment lies on the positive
side whenever the signed moment is nonnegative. -/
theorem odd_split (w f : X → ℝ) {p : ℕ} (hp : Odd p)
    (hs : 0 ≤ ∑ x, w x*(f x)^p) :
    ∑ x, w x*|f x|^p ≤ 2 * ∑ x, w x*(max (f x) 0)^p := by
  have id (z : ℝ) : 2*(max z 0)^p = z^p + |z|^p := by
    by_cases h : 0 ≤ z
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h), hp.neg_pow,
        zero_pow (show p ≠ 0 by obtain ⟨k,hk⟩ := hp; omega)]; ring
  have e : 2 * ∑ x, w x*(max (f x) 0)^p =
      (∑ x, w x*(f x)^p) + ∑ x, w x*|f x|^p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    calc
      _ = w x * (2*(max (f x) 0)^p) := by ring
      _ = _ := by rw [id]; ring
  linarith

/-- The integer multiplying the moment order depends only on the discrepancy
threshold. -/
theorem exists_order_factor {e : ℝ} (he : 0 < e) :
    ∃ k : ℕ, (1+e/2)^(k+1) ≤ (e/4)*(1+3*e/4)^k := by
  have ha : 0 < 1+e/2 := by linarith
  have hr : 1 < (1+3*e/4)/(1+e/2) := (one_lt_div ha).mpr (by linarith)
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop
    (4*(1+e/2)/e)).exists
  refine ⟨k,?_⟩
  change 4*(1+e/2)/e ≤ ((1+3*e/4)/(1+e/2))^k at hk
  rw [div_pow] at hk
  have hg := (div_le_div_iff₀ he (pow_pos ha k)).mp hk
  rw [pow_succ]
  nlinarith only [hg]

/-- One factor works for every odd p≥5, independently of the finite set and
weights. The hypothesis on signed moments follows from the Gram identity. -/
theorem amplify {e : ℝ} (he : 0 < e) :
    ∃ K : ℕ, 0 < K ∧ ∀ (w f : X → ℝ), (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
      ∀ p : ℕ, 5 ≤ p → Odd p → 0 ≤ (∑ x, w x*(f x)^p) →
      e^p ≤ (∑ x, w x*|f x|^p) →
      (1+e/2)^(K*p) ≤ ∑ x, w x*|1+f x|^(K*p) := by
  obtain ⟨k,hk⟩ := exists_order_factor he
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro w f hw mass p hp odd hs habs
  classical
  let t : ℝ := 3*e/4
  let H := Finset.univ.filter (fun x => t ≤ f x)
  let L := Finset.univ.filter (fun x => ¬t ≤ f x)
  have ht : 0 < t := by dsimp [t]; positivity
  have low : ∑ x ∈ L, w x*(max (f x) 0)^p ≤ t^p := calc
    _ ≤ ∑ x ∈ L, w x*t^p := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
        (max_le (le_of_not_ge (Finset.mem_filter.mp hx).2) ht.le) _) (hw x)
    _ ≤ ∑ x, w x*t^p := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun x _ _ => mul_nonneg (hw x) (pow_nonneg ht.le _))
    _ = t^p := by rw [← Finset.sum_mul, mass, one_mul]
  have ratio : (3/4:ℝ)^p ≤ 1/4 := calc
    _ ≤ (3/4:ℝ)^5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
    _ ≤ _ := by norm_num
  have tpow : t^p ≤ e^p/4 := by
    have hh := mul_le_mul_of_nonneg_right ratio (pow_nonneg he.le p)
    rw [show t = 3/4*e by dsimp [t]; ring, mul_pow]
    linarith
  have hl := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => t ≤ f x)
    (fun x => w x*(max (f x) 0)^p)
  change (∑ x ∈ H, _) + (∑ x ∈ L, _) = _ at hl
  have half := odd_split w f odd hs
  have rich : e^p/4 ≤ ∑ x ∈ H, w x*(max (f x) 0)^p := by linarith
  have core (x : X) (hx : x ∈ H) : (1+t)^k * max (f x) 0 ≤ |1+f x|^(k+1) := by
    have hit := (Finset.mem_filter.mp hx).2
    have fx : 0 ≤ f x := ht.le.trans hit
    rw [max_eq_left fx, abs_of_nonneg (by linarith), pow_succ]
    apply mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) fx
      (pow_nonneg (by linarith) _)
  have scale : (e/4)^p ≤ e^p/4 := by
    have hfour : (4:ℝ) ≤ 4^p := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 1 ≤ p))
    rw [div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg he.le _) (by norm_num) hfour
  calc
    (1+e/2)^((k+1)*p) = ((1+e/2)^(k+1))^p := pow_mul .. 
    _ ≤ ((e/4)*(1+t)^k)^p := pow_le_pow_left₀ (by positivity) hk _
    _ = (((1+t)^k)^p)*(e/4)^p := by rw [mul_pow]; ring
    _ ≤ (((1+t)^k)^p)*(∑ x ∈ H, w x*(max (f x) 0)^p) :=
      mul_le_mul_of_nonneg_left (scale.trans rich) (by positivity)
    _ ≤ ∑ x ∈ H, w x*|1+f x|^((k+1)*p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x hx
      calc
        _ = w x*(((1+t)^k*max (f x) 0)^p) := by rw [mul_pow]; ring
        _ ≤ _ := by
          rw [pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (core x hx) p) (hw x)
    _ ≤ ∑ x, w x*|1+f x|^((k+1)*p) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun x _ _ => mul_nonneg (hw x) (pow_nonneg (abs_nonneg _) _))

/-- Weighted moments over a probability space increase after taking their
order roots. This formulation avoids roots and permits every real order. -/
theorem lift_moment (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (mass : ∑ x, w x = 1) {e p q : ℝ} (he : 0 ≤ e) (hp : 0 < p) (hpq : p ≤ q)
    (h : e^p ≤ ∑ x, w x*(f x)^p) : e^q ≤ ∑ x, w x*(f x)^q := by
  let u := q/p
  have hu : 1 ≤ u := (one_le_div hp).2 hpq
  have hu' : p*u = q := by dsimp [u]; field_simp
  have j := (convexOn_rpow hu).map_sum_le (t := Finset.univ) (w := w)
    (p := fun x => (f x)^p) (fun x _ => hw x) mass (fun x _ => Real.rpow_nonneg (hf x) p)
  simp only [smul_eq_mul] at j
  calc
    e^q = (e^p)^u := by rw [← Real.rpow_mul he, hu']
    _ ≤ (∑ x, w x*(f x)^p)^u := Real.rpow_le_rpow (Real.rpow_nonneg he p) h (by linarith)
    _ ≤ ∑ x, w x*((f x)^p)^u := j
    _ = _ := by simp_rw [← Real.rpow_mul (hf _) p u, hu']

section Group
variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def autocorr (a : G → ℝ) (d : G) : ℝ := ∑ z, a z * a (z-d)

theorem corr_as_gram (a : G → ℝ) (x y : G) :
    autocorr a (x-y) = ∑ s, a (x+s)*a (y+s) := by
  unfold autocorr
  have he := Equiv.sum_comp (Equiv.addLeft x) (fun z => a z * a (z-(x-y)))
  simpa only [Equiv.coe_addLeft, show ∀ s, x+s-(x-y)=y+s by intro s; abel] using he.symm

/-- Shkredov's physical-space proof of positivity for signed correlations.
All group sums here use counting measure. -/
theorem autocorr_moment (h a : G → ℝ) (p : ℕ) :
    0 ≤ ∑ d, autocorr h d * (autocorr a d)^p := by
  have e : (∑ d, autocorr h d*(autocorr a d)^p) =
      ∑ x, ∑ y, (h x*h y)*(∑ s, a (x+s)*a (y+s))^p := by
    simp only [autocorr, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have hsub := Equiv.sum_comp (Equiv.subLeft x)
      (fun y => (h x*h y)*(autocorr a (x-y))^p)
    change (∑ d, h x*h (x-d)*(autocorr a d)^p) = _
    simpa [corr_as_gram a] using hsub
  rw [e]
  exact gram_moment h (fun x s => a (x+s)) p

/-- In the local arithmetic application the weight is a normalized
autocorrelation and the signal a signed autocorrelation. A single linear
bound for the output order works at all input orders at least one. -/
theorem autocorr_unbalance {e : ℝ} (he : 0 < e) :
    ∃ C : ℕ, ∀ (h a : G → ℝ), (∀ d, 0 ≤ autocorr h d) → (∑ d, autocorr h d) = 1 →
      ∀ p : ℕ, 0 < p → e^p ≤ ∑ d, autocorr h d*|autocorr a d|^p →
      ∃ q : ℕ, 0 < q ∧ q ≤ C*p ∧
        (1+e/2)^q ≤ ∑ d, autocorr h d*|1+autocorr a d|^q := by
  obtain ⟨K,hK,hh⟩ := amplify (X := G) he
  refine ⟨7*K,?_⟩
  intro h a hw mass p hp habs
  let j := 2*p+5
  have hj : 5 ≤ j := by dsimp [j]; omega
  have hodd : Odd j := ⟨p+2, by dsimp [j]; omega⟩
  have lift : e^j ≤ ∑ d, autocorr h d*|autocorr a d|^j := by
    have up : (p:ℝ) ≤ j := by exact_mod_cast (show p ≤ j by dsimp [j]; omega)
    have e' := lift_moment (autocorr h) (fun d => |autocorr a d|) hw
      (fun d => abs_nonneg _) mass he.le (show (0:ℝ)<p by exact_mod_cast hp) up
    simpa only [Real.rpow_natCast] using e' (by simpa only [Real.rpow_natCast] using habs)
  refine ⟨K*j,Nat.mul_pos hK (by omega),?_,hh _ _ hw mass j hj hodd (autocorr_moment h a j) lift⟩
  calc
    K*j ≤ K*(7*p) := Nat.mul_le_mul_left _ (by dsimp [j]; omega)
    _ = _ := by ring

end Group
end R3.Unbalancing
