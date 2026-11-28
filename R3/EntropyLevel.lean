import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # A large logarithmic-density superlevel

Select a superlevel of a finite distribution on the dyadic scales from half
the Shannon deficit to the log-density cap. The product of its height and its
probability controls the deficit up to the number of scales.
-/

open Finset
namespace R3.EntropyLevel

/-- Density levels are literal subsets of the finite underlying space. -/
noncomputable def level {X : Type*} [Fintype X] (score : X → ℝ) (t : ℝ) : Finset X :=
  univ.filter (fun x => t ≤ score x)

private theorem dyadic_cover (x a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    min x (a * 2^n) ≤ a + ∑ j ∈ range n, if a * 2^j ≤ x then a * 2^j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let b : ℝ := a * 2^n
    have hb : 0 ≤ b := mul_nonneg ha (by positivity)
    rw [sum_range_succ, pow_succ, ← mul_assoc]
    change min x (b * 2) ≤ a + (_ + if b ≤ x then b else 0)
    have h : min x (b * 2) ≤ min x b + (if b ≤ x then b else 0) := by
      by_cases hbx : b ≤ x
      · rw [ite_eq_left hbx, min_eq_right hbx]
        linarith [min_le_right x (b * 2)]
      · have hxb : x ≤ b := le_of_not_ge hbx
        rw [ite_eq_right hbx, min_eq_left hxb, min_eq_left (by linarith : x ≤ b * 2)]
        simp
    linarith

/-- The dyadic layer bound for any normalized nonnegative weights. The
score may take negative values, including outside its positive superlevels. -/
theorem dyadic_mass {X : Type*} [Fintype X] (p score : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hpn : ∑ x, p x = 1) (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (hcap : ∀ x, score x ≤ a * 2^n) :
    (∑ x, p x * score x) ≤ a +
      ∑ j ∈ range n, (a * 2^j) * ∑ x ∈ level score (a * 2^j), p x := by
  classical
  let f := fun (x : X) (j : ℕ) => if a * 2^j ≤ score x then a * 2^j else 0
  have hh (x) : score x ≤ a + ∑ j ∈ range n, f x j := by
    simpa [f, min_eq_left (hcap x)] using dyadic_cover (score x) a ha n
  calc
    _ ≤ ∑ x, p x * (a + ∑ j ∈ range n, f x j) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (hp x)
    _ = a + ∑ j ∈ range n, ∑ x, p x * f x j := by
      simp_rw [mul_add, mul_sum]
      rw [sum_add_distrib, ← sum_mul, hpn, one_mul, sum_comm]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro j _
      rw [level, sum_filter, mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hx : a * 2^j ≤ score x <;> simp [f, hx, mul_comm]

/-- Some actual level pays for its inverse probability by its log height. -/
theorem select_level {X : Type*} [Fintype X] (p score : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hpn : ∑ x, p x = 1) {D : ℝ} (hD : 0 < D)
    (hmean : D ≤ ∑ x, p x * score x) (n : ℕ) (hn : 0 < n)
    (hcap : ∀ x, score x ≤ (D/2) * 2^n) :
    ∃ j < n, D / (2 * (n : ℝ)) ≤
       ((D/2) * 2^j) * ∑ x ∈ level score ((D/2) * 2^j), p x := by
  classical
  have all := dyadic_mass p score hp hpn (D/2) (by linarith) n hcap
  by_contra! h
  have sumlt := sum_lt_sum_of_nonempty (show (range n).Nonempty from ⟨0,mem_range.mpr hn⟩)
    (fun j (hj : j ∈ range n) => h j (mem_range.mp hj))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have eq : (∑ _j ∈ range n, D / (2 * (n : ℝ))) = D/2 := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [eq] at sumlt
  linarith

/-- The logarithmic density levels of an actual probability distribution have
the promised cardinality contrast with respect to the reference size W. -/
theorem log_level_contrast {X : Type*} [Fintype X] (p : X → ℝ) {W t : ℝ}
    (hW : 0 < W) (ht : 0 < t) (hp : ∀ x, 0 ≤ p x) :
    (level (fun x => Real.log (W * p x)) t).card * Real.exp t ≤
      W * ∑ x ∈ level (fun x => Real.log (W * p x)) t, p x := by
  classical
  let H := level (fun x => Real.log (W * p x)) t
  have pt x (hx : x ∈ H) : Real.exp t ≤ W * p x := by
    have hx' : t ≤ Real.log (W * p x) := (mem_filter.mp hx).2
    have px : p x ≠ 0 := by
      intro hz
      rw [hz,mul_zero,Real.log_zero] at hx'
      linarith
    exact (Real.le_log_iff_exp_le (mul_pos hW (lt_of_le_of_ne (hp x) (Ne.symm px)))).1 hx'
  change (H.card : ℝ) * Real.exp t ≤ W * ∑ x ∈ H, p x
  rw [mul_sum]
  simpa using sum_le_sum pt

/-- Select a subset of the original space, with all three numerical
conclusions on that same subset. No independent choice of a height or mass
witness is required. -/
theorem log_level {X : Type*} [Fintype X] (p : X → ℝ) {W D : ℝ} (hW : 0 < W)
    (hp : ∀ x, 0 ≤ p x) (hpn : ∑ x, p x = 1) (hD : 0 < D)
    (hmean : D ≤ ∑ x, p x * Real.log (W * p x)) (n : ℕ) (hn : 0 < n)
    (hcap : ∀ x, Real.log (W * p x) ≤ (D/2) * 2^n) :
    ∃ j < n, ∃ H : Finset X,
      H = level (fun x => Real.log (W * p x)) ((D/2) * 2^j) ∧ H.Nonempty ∧
      D / (2 * (n : ℝ)) ≤ ((D/2) * 2^j) * ∑ x ∈ H, p x ∧
      (H.card : ℝ) * Real.exp ((D/2) * 2^j) ≤ W * ∑ x ∈ H, p x := by
  obtain ⟨j,hj,hit⟩ := select_level p _ hp hpn hD hmean n hn hcap
  let t : ℝ := (D/2) * 2^j
  let H := level (fun x => Real.log (W * p x)) t
  have pos : 0 < D / (2 * (n : ℝ)) := by positivity
  have hH : H.Nonempty := by
    by_contra he
    have hz : H = ∅ := not_nonempty_iff_eq_empty.mp he
    change D / (2 * (n : ℝ)) ≤ t * ∑ x ∈ H, p x at hit
    simp [hz] at hit
    linarith
  exact ⟨j,hj,H,rfl,hH,hit,log_level_contrast p hW (by dsimp [t]; positivity) hp⟩


/-- The number of dyadic levels needed to cover [D/2,K]. -/
noncomputable def horizon (D K : ℝ) : ℕ :=
  ⌈Real.log (2*K/D) / Real.log 2⌉₊

theorem horizon_spec {D K : ℝ} (hD : 0 < D) (hDK : D ≤ K) :
    0 < horizon D K ∧ K ≤ (D/2) * 2^(horizon D K) ∧
    (horizon D K : ℝ) < 1 + Real.log (2*K/D) / Real.log 2 := by
  have hr : 1 < 2*K/D := (lt_div_iff₀ hD).2 (by linarith)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lr : 0 < Real.log (2*K/D) := Real.log_pos hr
  have rat : 0 < Real.log (2*K/D) / Real.log 2 := div_pos lr l2
  have c : Real.log (2*K/D) / Real.log 2 ≤ (horizon D K : ℝ) :=
    Nat.le_ceil _
  have cp := (div_le_iff₀ l2).1 c
  rw [← Real.log_pow] at cp
  have pos : 0 < (2:ℝ)^(horizon D K) := by positivity
  have power := (Real.log_le_log_iff (by linarith : 0 < 2*K/D) pos).1 cp
  have hd := (div_le_iff₀ hD).1 power
  refine ⟨Nat.ceil_pos.mpr rat,by nlinarith,?_⟩
  simpa [horizon,add_comm] using Nat.ceil_lt_add_one rat.le

/-- A level of a distribution with the number of levels computed from its
actual mean and a pointwise log-density cap. -/
theorem from_cap {X : Type*} [Fintype X] (p : X → ℝ) {W D K : ℝ}
    (hW : 0 < W) (hp : ∀ x, 0 ≤ p x) (hpn : ∑ x, p x = 1) (hD : 0 < D)
    (hmean : D ≤ ∑ x, p x * Real.log (W * p x))
    (hcap : ∀ x, Real.log (W * p x) ≤ K) :
    ∃ t : ℝ, ∃ H : Finset X, D/2 ≤ t ∧ H.Nonempty ∧
      H = level (fun x => Real.log (W * p x)) t ∧
      D / (2 * (1 + Real.log (2*K/D) / Real.log 2)) ≤ t * ∑ x ∈ H, p x ∧
      (H.card : ℝ) * Real.exp t ≤ W * ∑ x ∈ H, p x := by
  have meanCap := sum_le_sum (fun x (_ : x ∈ (univ : Finset X)) =>
    mul_le_mul_of_nonneg_left (hcap x) (hp x))
  rw [← sum_mul,hpn,one_mul] at meanCap
  have ⟨hn,hcut,hlog⟩ := horizon_spec hD (hmean.trans meanCap)
  obtain ⟨j,_,H,heq,hH,hnum,hcard⟩ := log_level p hW hp hpn hD hmean
    (horizon D K) hn (fun x => (hcap x).trans hcut)
  have den : 0 < (2:ℝ) * (horizon D K) := by positivity
  have cmp : 2*(horizon D K : ℝ) ≤ 2*(1+Real.log (2*K/D)/Real.log 2) := by linarith
  have one : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num) 
  refine ⟨_,H,?_,hH,heq,(div_le_div_of_nonneg_left hD.le den cmp).trans hnum,hcard⟩
  nlinarith [mul_nonneg (by linarith : 0 ≤ D/2) (sub_nonneg.mpr one)]

end R3.EntropyLevel
