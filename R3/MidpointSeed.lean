import R3.LocalMomentTransfer
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log

/-! A concrete initial arithmetic seed, with no local increment hypothesis.
A progression-free set has an exact deficiency at each of its doubles.
The local sum-to-difference comparison and positive odd correlations lift
that deficiency to a large moment of the uncentered difference distribution. -/

open scoped BigOperators
open Finset R3.Unbalancing R3.RichExtraction R3.LocalMomentTransfer

namespace R3.MidpointSeed

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def ind (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

omit [AddCommGroup G] in
theorem mass_ind (A : Finset G) : ∑ x, ind A x = A.card := by
  classical
  simp [ind]

theorem midpoint_count {A : Finset G} (hf : ThreeAPFree (A : Set G)) {a : G} (ha : a ∈ A) :
    conv (ind A) (ind A) (a+a) = 1 := by
  classical
  unfold conv
  rw [Finset.sum_eq_single a]
  · simp [ind, ha]
  · intro b _ hba
    by_cases hb : b ∈ A
    · have hc : a+a-b ∉ A := by
        intro hu
        exact hba (hf hb ha hu (show b+(a+a-b)=a+a by abel))
      simp [ind,hc]
    · simp [ind,hb]
  · simp

def doubles (A : Finset G) : Finset G := A.image (fun a => a+a)

omit [Fintype G] in
theorem card_doubles {A : Finset G} (hf : ThreeAPFree (A : Set G)) :
    (doubles A).card = A.card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy eq
  exact hf hx hy hx eq

/-- The normalization makes its arithmetic self-convolution exactly minus
one plus the density of two independent draws summed in the group. -/
noncomputable def balanced (A : Finset G) (x : G) : ℝ :=
  Real.sqrt (Fintype.card G) / A.card * (ind A x - (A.card : ℝ)/Fintype.card G)

private theorem center_expansion (A : Finset G) (z : G) (a : ℝ) :
    conv (fun x => ind A x-a) (fun x => ind A x-a) z =
      conv (ind A) (ind A) z - 2*a*A.card + (Fintype.card G:ℝ)*a^2 := by
  have mass' : ∑ x, ind A (z-x) = A.card :=
    (Equiv.sum_comp (Equiv.subLeft z) (ind A)).trans (mass_ind A)
  have ht (x : G) : (ind A x-a)*(ind A (z-x)-a) =
      ind A x*ind A (z-x) - ind A x*a - a*ind A (z-x) + a^2 := by ring
  simp only [conv, ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, mass_ind, mass', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem corr_center_expansion (A : Finset G) (z : G) (a : ℝ) :
    autocorr (fun x => ind A x-a) z =
      autocorr (ind A) z - 2*a*A.card + (Fintype.card G:ℝ)*a^2 := by
  have mass' : ∑ x, ind A (x-z) = A.card :=
    (Equiv.sum_comp (Equiv.subRight z) (ind A)).trans (mass_ind A)
  have ht (x : G) : (ind A x-a)*(ind A (x-z)-a) =
      ind A x*ind A (x-z) - ind A x*a - a*ind A (x-z) + a^2 := by ring
  simp only [autocorr, ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, mass_ind, mass', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private theorem norm_scale {n s u : ℝ} (hn : 0 < n) (hs : 0 < s) :
    (Real.sqrt n/s)^2 * (u-2*(s/n)*s+n*(s/n)^2) = n/s^2*u-1 := by
  rw [div_pow, Real.sq_sqrt hn.le]
  field_simp
  ring

theorem balanced_convolution {A : Finset G} (hA : A.Nonempty) (z : G) :
    conv (balanced A) (balanced A) z =
      (Fintype.card G : ℝ)/(A.card:ℝ)^2*conv (ind A) (ind A) z-1 := by
  let c : ℝ := Real.sqrt (Fintype.card G)/A.card
  let a : ℝ := (A.card:ℝ)/Fintype.card G
  have scale : conv (balanced A) (balanced A) z =
      c^2 * conv (fun x => ind A x-a) (fun x => ind A x-a) z := by
    unfold conv
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    change (c*(ind A i-a))*(c*(ind A (z-i)-a)) = _
    ring
  rw [scale,center_expansion]
  exact norm_scale (by exact_mod_cast Fintype.card_pos (α := G))
    (by exact_mod_cast hA.card_pos)

theorem balanced_correlation {A : Finset G} (hA : A.Nonempty) (z : G) :
    1+autocorr (balanced A) z =
      (Fintype.card G : ℝ)/(A.card:ℝ)^2*autocorr (ind A) z := by
  let c : ℝ := Real.sqrt (Fintype.card G)/A.card
  let a : ℝ := (A.card:ℝ)/Fintype.card G
  have scale : autocorr (balanced A) z = c^2 * autocorr (fun x => ind A x-a) z := by
    unfold autocorr
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    change (c*(ind A i-a))*(c*(ind A (i-z)-a)) = _
    ring
  rw [scale,corr_center_expansion]
  have e := norm_scale (n := (Fintype.card G:ℝ)) (s := A.card) (u := autocorr (ind A) z)
    (by exact_mod_cast Fintype.card_pos (α := G)) (by exact_mod_cast hA.card_pos)
  change 1+_ = _
  dsimp [c,a]
  linarith

noncomputable def ambientLaw (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹

omit [DecidableEq G] in
theorem mass_ambientLaw : ∑ x : G, ambientLaw x = 1 := by
  simp [ambientLaw, Fintype.card_ne_zero]

omit [DecidableEq G] in
theorem conv_ambientLaw (z : G) : conv ambientLaw ambientLaw z = ambientLaw z := by
  simp [conv,ambientLaw, Fintype.card_ne_zero]

omit [DecidableEq G] in
theorem corr_ambientLaw (z : G) : autocorr ambientLaw z = ambientLaw z := by
  simp [autocorr,ambientLaw, Fintype.card_ne_zero]

/-- The arithmetic hypothesis alone supplies a discrepancy on a set of
density exactly |A|/|G|. Its even moment survives replacing sums by differences. -/
theorem even_seed {A : Finset G} (hA : A.Nonempty) (hf : ThreeAPFree (A : Set G))
    (large : 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ)^2) (m : ℕ) :
    (A.card : ℝ)/(Fintype.card G) * (1/2:ℝ)^(2*m) ≤
      ∑ z, ambientLaw z * |autocorr (balanced A) z|^(2*m) := by
  classical
  let f := balanced A
  have ev := even_two_mul m
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hs : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hn' : (Fintype.card G:ℝ)/(A.card:ℝ)^2 ≤ 1/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    linarith
  have hole (z : G) (hz : z ∈ doubles A) : (1/2:ℝ)^(2*m) ≤ (conv f f z)^(2*m) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hval : conv f f (x+x) ≤ -(1/2:ℝ) := by
      rw [show f = balanced A from rfl, balanced_convolution hA, midpoint_count hf hx, mul_one]
      linarith
    rw [← ev.pow_abs (conv f f (x+x))]
    apply pow_le_pow_left₀ (by norm_num)
    rw [abs_of_nonpos (by linarith)]
    linarith
  calc
    _ = ∑ z ∈ doubles A, ambientLaw z * (1/2:ℝ)^(2*m) := by
      simp [ambientLaw,card_doubles hf, div_eq_mul_inv, mul_assoc]
    _ ≤ ∑ z ∈ doubles A, ambientLaw z * (conv f f z)^(2*m) := by
      apply sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (hole z hz) (inv_nonneg.mpr hn.le)
    _ ≤ ∑ z, ambientLaw z * (conv f f z)^(2*m) := by
      apply Finset.sum_le_univ_sum_of_nonneg
      intro z
      exact mul_nonneg (inv_nonneg.mpr hn.le) (ev.pow_nonneg _)
    _ ≤ ∑ z, ambientLaw z * |autocorr f z|^(2*m) := by
      simpa only [conv_ambientLaw, corr_ambientLaw, ev.pow_abs] using
        self_moment_le (ambientLaw (G := G)) f (2*m)

/-- The density-normalized difference count. Its group average equals one. -/
noncomputable def differenceDensity (A : Finset G) (z : G) : ℝ :=
  (Fintype.card G : ℝ)/(A.card:ℝ)^2 * autocorr (ind A) z

theorem differenceDensity_nonneg (A : Finset G) (z : G) : 0 ≤ differenceDensity A z := by
  unfold differenceDensity
  apply mul_nonneg (by positivity)
  unfold autocorr
  apply sum_nonneg
  intro x _
  exact mul_nonneg (by simp [ind]; split <;> norm_num) (by simp [ind]; split <;> norm_num)

/-- A designated coefficient in the binomial expansion is a lower bound
whenever every signed moment against the given weight is nonnegative. -/
theorem binomial_lower {X : Type*} [Fintype X] (w F : X → ℝ)
    (hs : ∀ i : ℕ, 0 ≤ ∑ x, w x * (F x)^i) {p q : ℕ} (hpq : p ≤ q) :
    (q.choose p : ℝ) * (∑ x, w x * (F x)^p) ≤ ∑ x, w x * (1+F x)^q := by
  have e : (∑ x, w x * (1+F x)^q) =
        ∑ i ∈ Finset.range (q+1), (q.choose i : ℝ) * (∑ x, w x * (F x)^i) := by
    simp_rw [add_comm 1 (F _),add_pow, one_pow, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    ring
  rw [e]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hs i))
    (Finset.mem_range.mpr (by omega))

private theorem choose_blocks (m : ℕ) : 120^m ≤ (16*m).choose (2*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ 16 m, Nat.mul_succ 2 m, Nat.add_choose_eq]
    have h := Finset.single_le_sum (s := Finset.antidiagonal (2*m+2))
      (f := fun ij : ℕ × ℕ => (16*m).choose ij.1 * (16:ℕ).choose ij.2)
      (fun _ _ => Nat.zero_le _)
      (show (2*m,2) ∈ Finset.antidiagonal (2*m+2) from Finset.mem_antidiagonal.mpr rfl)
    exact (Nat.mul_le_mul_right 120 ih).trans (by simpa [Nat.choose] using h)

/-- Explicit global order. The constant 16 applies to every finite abelian
group and to every progression-free input satisfying the size alternative. -/
theorem high_moment_at {A : Finset G} (hA : A.Nonempty) (hf : ThreeAPFree (A : Set G))
    (large : 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ)^2)
    (m : ℕ) (hd : (1/2:ℝ)^(2*m) ≤ (A.card:ℝ)/Fintype.card G) :
    (9/8:ℝ)^(16*m) ≤ ∑ z, ambientLaw z * (differenceDensity A z)^(16*m) := by
  let f := balanced A
  have ev := even_two_mul m
  have low := even_seed hA hf large m
  have scale : (1/4:ℝ)^(2*m) ≤ (A.card:ℝ)/Fintype.card G * (1/2:ℝ)^(2*m) := by
    calc
      _ = (1/2:ℝ)^(2*m) * (1/2:ℝ)^(2*m) := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
  have signed (i : ℕ) : 0 ≤ ∑ z, ambientLaw z * (autocorr f z)^i := by
    simpa only [corr_ambientLaw] using autocorr_moment (ambientLaw (G := G)) f i
  have base : (1/4:ℝ)^(2*m) ≤ ∑ z, ambientLaw z * (autocorr f z)^(2*m) := by
    simpa only [f, ev.pow_abs] using scale.trans low
  have block : (120:ℝ)^m ≤ ((16*m).choose (2*m):ℝ) := by exact_mod_cast choose_blocks m
  have uplift := binomial_lower ambientLaw (autocorr f) signed (show 2*m ≤ 16*m by omega)
  have shift (z : G) : 1+autocorr f z = differenceDensity A z := balanced_correlation hA z
  simp_rw [shift] at uplift
  apply le_trans _ uplift
  calc
    _ = ((9/8:ℝ)^16)^m := pow_mul _ _ _
    _ ≤ ((120:ℝ)*(1/4)^2)^m := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = (120:ℝ)^m * (1/4)^(2*m) := by rw [mul_pow, pow_mul]
    _ ≤ _ := mul_le_mul block base (by positivity) (by positivity)

/-- A constructive logarithmic choice of the half-order through the inverse
density: take one plus the upper binary logarithm of 1+floor(|G|/|A|). -/
noncomputable def halfOrder (A : Finset G) : ℕ := Nat.clog 2 (Fintype.card G / A.card + 1)+1

omit [DecidableEq G] in
theorem halfOrder_spec {A : Finset G} (hA : A.Nonempty) :
    (1/2:ℝ)^(2*halfOrder A) ≤ (A.card:ℝ)/Fintype.card G := by
  let b := Fintype.card G / A.card + 1
  have H : b ≤ 2^(Nat.clog 2 b) := Nat.le_pow_clog (by decide) b
  have hg : Fintype.card G < b * A.card := by
    dsimp [b]
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (Fintype.card G) hA.card_pos
  have hm : Nat.clog 2 b ≤ 2*halfOrder A := by
    change Nat.clog 2 b ≤ 2*(Nat.clog 2 b+1)
    omega
  have hpow : 2^(Nat.clog 2 b) ≤ 2^(2*halfOrder A) :=
    Nat.pow_le_pow_right (by decide) hm
  have hn := hg.le.trans (Nat.mul_le_mul_right _ (H.trans hpow))
  have hn' : (Fintype.card G:ℝ) ≤ (2:ℝ)^(2*halfOrder A)*A.card := by exact_mod_cast hn
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hG]
  simpa [mul_comm] using hn'

/-- Starting from the progression-free set itself, the actual difference
count already has a superunit moment at the explicitly bounded order. -/
theorem initial_high_moment {A : Finset G} (hA : A.Nonempty) (hf : ThreeAPFree (A : Set G))
    (large : 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ)^2) :
    (9/8:ℝ)^(16*halfOrder A) ≤ ∑ z, ambientLaw z * (differenceDensity A z)^(16*halfOrder A) :=
  high_moment_at hA hf large _ (halfOrder_spec hA)

end R3.MidpointSeed
