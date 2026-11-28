import R3.Empirical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sub-Gaussian fluctuations of the square root of an empirical mean

The coordinates take values in [0,1]. Independent coordinate swaps in two
samples reduce their square-root difference to a Rademacher sum whose squared
coefficient norm is at most the reciprocal sample size.
-/

open Finset
open R3.Empirical
namespace R3.RootEmpirical

set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

private theorem av_mono {u v : A → ℝ} (h : ∀ a, u a ≤ v a) : mean u ≤ mean v :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

private theorem av_const (c : ℝ) : mean (fun _ : A => c) = c := by
  simp [mean, Fintype.card_ne_zero]

private theorem av_eq {u v : A → ℝ} (h : ∀ x, u x = v x) : mean u = mean v :=
  congrArg mean (funext h)

private theorem av_pair (F : A × B → ℝ) :
    mean F = mean (fun a => mean (fun b => F (a,b))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  ring

private theorem av_equiv (e : A ≃ B) (f : B → ℝ) : mean (fun a => f (e a)) = mean f := by
  simp only [mean, Equiv.sum_comp, Fintype.card_congr e]

private theorem av_comm (f : A → B → ℝ) :
    mean (fun a => mean (f a)) = mean (fun b => mean (fun a => f a b)) := by
  simp only [mean, ← sum_div]
  rw [sum_comm]
  ring

private theorem jensen_exp (f : A → ℝ) : Real.exp (mean f) ≤ mean (fun a => Real.exp (f a)) := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := convexOn_exp.map_sum_le (t := (univ : Finset A))
    (w := fun _ => (Fintype.card A : ℝ)⁻¹) (p := f)
    (fun _ _ => by positivity) (by simp [hc]) (fun _ _ => Set.mem_univ _)
  simpa only [mean, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using h

private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem signed_exp {m : ℕ} (w : Fin m → ℝ) :
    mean (fun s : Fin m → Bool => Real.exp (∑ i, sign (s i) * w i)) ≤
      Real.exp ((∑ i, (w i)^2) / 2) := by
  have identity : mean (fun s : Fin m → Bool => Real.exp (∑ i, sign (s i) * w i)) =
      ∏ i, Real.cosh (w i) := by
    have enum := (Fintype.prod_sum (κ := fun _ : Fin m => Bool)
      (fun i s => Real.exp (sign s * w i))).symm
    simp only [mean, Real.exp_sum]
    rw [enum]
    simp [sign, Real.cosh_eq, Finset.prod_div_distrib]
  rw [identity, Finset.sum_div, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
    (fun i _ => Real.cosh_le_exp_half_sq _)

private theorem signed_cosh {m : ℕ} (w : Fin m → ℝ) :
    mean (fun s : Fin m → Bool => Real.cosh (∑ i, sign (s i) * w i)) ≤
      Real.exp ((∑ i, (w i)^2) / 2) := by
  have hp := signed_exp w
  have hn := signed_exp (fun i => -w i)
  simp only [neg_sq, mul_neg, sum_neg_distrib] at hn
  unfold mean at *
  simp only [Real.cosh_eq, ← sum_div, sum_add_distrib]
  simp only at hp hn
  have heq (x y z : ℝ) : (x+y)/2/z = (x/z+y/z)/2 := by ring
  rw [heq]
  linarith only [hp, hn]

private theorem root_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a-b| / Real.sqrt (a+b) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0,hb0]
  apply (le_div_iff₀ (Real.sqrt_pos.2 h)).2
  have hab : a-b = (Real.sqrt a-Real.sqrt b)*(Real.sqrt a+Real.sqrt b) := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [hab, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg ha hb),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]



private def swap {m : ℕ} (s : Fin m → Bool) :
    (Fin m → A) × (Fin m → A) ≃ (Fin m → A) × (Fin m → A) where
  toFun z := (fun i => if s i then z.1 i else z.2 i, fun i => if s i then z.2 i else z.1 i)
  invFun z := (fun i => if s i then z.1 i else z.2 i, fun i => if s i then z.2 i else z.1 i)
  left_inv z := by ext i <;> cases h : s i <;> simp [h]
  right_inv z := by ext i <;> cases h : s i <;> simp [h]

private theorem conditional_cosh {m : ℕ} (hm : 0 < m) (f : A → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc 0 1) (t : ℝ) (z : (Fin m → A) × (Fin m → A)) :
    mean (fun s : Fin m → Bool =>
      Real.cosh (t * (Real.sqrt (empirical f ((swap s z).1)) - Real.sqrt (empirical f ((swap s z).2))))) ≤
      Real.exp (t^2/(2*m)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let T := empirical f z.1 + empirical f z.2
  let d := fun i => f (z.1 i) - f (z.2 i)
  let w := fun i => t / (m * Real.sqrt T) * d i
  have emp0 (x : Fin m → A) : 0 ≤ empirical f x :=
    div_nonneg (sum_nonneg fun i _ => (hf _).1) hm'.le
  have hT : 0 ≤ T := add_nonneg (emp0 _) (emp0 _)
  have sumT (s : Fin m → Bool) : empirical f (swap s z).1 + empirical f (swap s z).2 = T := by
    simp only [T, empirical, ← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    cases h : s i <;> simp [swap, h, add_comm]
  have diff (s : Fin m → Bool) :
      empirical f (swap s z).1 - empirical f (swap s z).2 = (∑ i, sign (s i)*d i)/m := by
    simp only [empirical, ← sub_div, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    cases h : s i <;> simp [swap, sign, d, h]
  have hcos (s : Fin m → Bool) :
      Real.cosh (t * (Real.sqrt (empirical f (swap s z).1) - Real.sqrt (empirical f (swap s z).2))) ≤
        Real.cosh (∑ i, sign (s i)*w i) := by
    apply Real.cosh_le_cosh.mpr
    have hgap := root_gap (emp0 (swap s z).1) (emp0 (swap s z).2)
    rw [sumT] at hgap
    have hlin : (∑ i, sign (s i)*w i) =
        t * (empirical f (swap s z).1 - empirical f (swap s z).2) / Real.sqrt T := by
      simp only [w, diff, div_eq_mul_inv, mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [hlin, abs_div, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hgap (abs_nonneg t)).trans_eq (by ring)
  have diff2 (i : Fin m) : (d i)^2 ≤ f (z.1 i) + f (z.2 i) := by
    have hx := hf (z.1 i)
    have hy := hf (z.2 i)
    dsimp only [d]
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), mul_nonneg hy.1 (sub_nonneg.mpr hy.2),
      mul_nonneg hx.1 hy.1]
  have hds : ∑ i, (d i)^2 ≤ (m : ℝ)*T := by
    apply (sum_le_sum (fun i _ => diff2 i)).trans_eq
    simp only [T, empirical, sum_add_distrib]
    field_simp
  have hw : ∑ i, (w i)^2 ≤ t^2/m := by
    simp only [w, mul_pow, ← Finset.mul_sum]
    by_cases hz : T = 0
    · simp [hz, div_nonneg (sq_nonneg t) hm'.le]
    · apply (mul_le_mul_of_nonneg_left hds (sq_nonneg _)).trans_eq
      rw [div_pow, mul_pow, Real.sq_sqrt hT]
      field_simp
  calc
    _ ≤ _ := av_mono hcos
    _ ≤ _ := signed_cosh w
    _ ≤ _ := Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))


private theorem mean_pair_symm (g : A → ℝ) (t : ℝ) :
    mean (fun z : A × A => Real.exp (t*(g z.1-g z.2))) =
      mean (fun z : A × A => Real.cosh (t*(g z.1-g z.2))) := by
  let e := Equiv.prodComm A A
  have hswap := av_equiv e (fun z : A × A => Real.exp (t*(g z.1-g z.2)))
  have heq : mean (fun z : A × A => Real.exp (-(t*(g z.1-g z.2)))) =
      mean (fun z : A × A => Real.exp (t*(g z.1-g z.2))) := by
    apply Eq.trans _ hswap
    apply av_eq
    intro z
    change Real.exp (-(t*(g z.1-g z.2))) = Real.exp (t*(g z.2-g z.1))
    congr 1
    ring
  unfold mean at *
  simp only [Real.cosh_eq, ← sum_div, sum_add_distrib]
  have alg (x y z : ℝ) : (x+y)/2/z = (x/z+y/z)/2 := by ring
  rw [alg, heq]
  ring

private theorem mean_centered_le_pair (g : A → ℝ) (t : ℝ) :
    mean (fun x => Real.exp (t*(g x-mean g))) ≤
      mean (fun z : A × A => Real.exp (t*(g z.1-g z.2))) := by
  rw [av_pair]
  apply av_mono
  intro a
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : mean (fun b => t*(g a-g b)) = t*(g a - mean g) := by
    simp only [mean, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [← h]
  exact jensen_exp _

/-- The centered square root of the empirical average has sub-Gaussian
variance proxy 1/m, uniformly in the population and its mean. -/
theorem sqrt_empirical_mgf {m : ℕ} (hm : 0 < m) (f : A → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc 0 1) (t : ℝ) :
    mean (fun x : Fin m → A => Real.exp (t * (Real.sqrt (empirical f x) -
      mean (fun y : Fin m → A => Real.sqrt (empirical f y))))) ≤ Real.exp (t^2/(2*m)) := by
  let g := fun x : Fin m → A => Real.sqrt (empirical f x)
  let F := fun z : (Fin m → A) × (Fin m → A) => Real.cosh (t*(g z.1-g z.2))
  have fixed (s : Fin m → Bool) : mean (fun z => F (swap s z)) = mean F := av_equiv (swap s) F
  calc
    _ ≤ _ := mean_centered_le_pair g t
    _ = mean F := mean_pair_symm g t
    _ = mean (fun s : Fin m → Bool => mean (fun z => F (swap s z))) := by
      simp only [fixed, av_const]
    _ = mean (fun z => mean (fun s => F (swap s z))) := av_comm _
    _ ≤ mean (fun _ : (Fin m → A) × (Fin m → A) => Real.exp (t^2/(2*m))) :=
      av_mono (fun z => conditional_cosh hm f hf t z)
    _ = _ := av_const _


private theorem av_add (u v : A → ℝ) :
    mean (fun a => u a + v a) = mean u + mean v := by simp only [mean, sum_add_distrib, add_div]

private theorem av_sub (u v : A → ℝ) :
    mean (fun a => u a - v a) = mean u - mean v := by simp only [mean, sum_sub_distrib, sub_div]

private theorem av_mul (c : ℝ) (u : A → ℝ) :
    mean (fun a => c * u a) = c * mean u := by simp only [mean, ← mul_sum]; ring

private theorem av_nonneg {u : A → ℝ} (h : ∀ a, 0 ≤ u a) : 0 ≤ mean u :=
  div_nonneg (sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

private theorem root_second_moment {m : ℕ} (hm : 0 < m) (f : A → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc 0 1) :
    mean (fun x : Fin m → A => (Real.sqrt (empirical f x))^2) = mean f := by
  have hroot (x : Fin m → A) : (Real.sqrt (empirical f x))^2 = empirical f x :=
    Real.sq_sqrt (div_nonneg (sum_nonneg fun i _ => (hf _).1) (Nat.cast_nonneg _))
  simp only [hroot]
  let d := mean (fun x : Fin m → A => empirical f x) - mean f
  let t : ℝ := 4*m*d
  have hJ := jensen_exp (fun x : Fin m → A => t * (empirical f x - mean f))
  have hM := R3.Empirical.empirical_mgf m hm f hf t
  have hid : mean (fun x : Fin m → A => t * (empirical f x - mean f)) = t*d := by
    rw [av_mul, av_sub (fun x : Fin m → A => empirical f x) (fun _ => mean f), av_const]
  have he := Real.exp_le_exp.mp (hJ.trans hM)
  rw [hid] at he
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have : t^2/(8*m) = 2*m*d^2 := by dsimp only [t]; field_simp; ring
  rw [this] at he
  have hd : d = 0 := by
    dsimp only [t] at he
    by_contra hdz
    nlinarith [mul_pos hm' (sq_pos_of_ne_zero hdz)]
  exact sub_eq_zero.mp hd

private theorem sq_le_exps (x : ℝ) : x^2 ≤ 4*(Real.exp x + Real.exp (-x)) := by
  have hb := Real.add_one_le_exp (|x|/2)
  have h : (|x|/2)^2 ≤ (Real.exp (|x|/2))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  rw [show (2:ℝ) * (|x|/2) = |x| by ring] at h
  rw [div_pow, sq_abs] at h
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx] at h
    linarith [Real.exp_pos x]

/-- The center in the exponential-moment inequality differs from the square
root of the population mean by at most an absolute multiple of 1/√m. -/
theorem sqrt_empirical_bias {m : ℕ} (hm : 0 < m) (f : A → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc 0 1) :
    |mean (fun x : Fin m → A => Real.sqrt (empirical f x)) - Real.sqrt (mean f)| ≤
      Real.sqrt (8 * Real.exp (1/2) / m) := by
  let g := fun x : Fin m → A => Real.sqrt (empirical f x)
  let b := mean g
  let s := Real.sqrt (m : ℝ)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : s^2 = m := Real.sq_sqrt hm'.le
  have hscale : s^2/(2*m) = 1/2 := by rw [hs]; field_simp
  have hp := sqrt_empirical_mgf hm f hf s
  have hn := sqrt_empirical_mgf hm f hf (-s)
  change mean (fun x => Real.exp (s*(g x-b))) ≤ _ at hp
  change mean (fun x => Real.exp ((-s)*(g x-b))) ≤ _ at hn
  simp only [neg_sq, neg_mul, hscale] at hp hn
  have hg := av_mono (fun x => sq_le_exps (s*(g x-b)))
  rw [av_mul 4, av_add] at hg
  have halg : mean (fun x => (s*(g x-b))^2) = m*(mean (fun x => (g x)^2)-b^2) := by
    calc
      _ = mean (fun x => (m:ℝ)*((g x)^2-((2*b)*g x)+b^2)) := by
        apply av_eq
        intro x
        rw [mul_pow, hs]
        ring
      _ = _ := by rw [av_mul, av_add, av_sub, av_mul, av_const]; dsimp only [b]; ring
  rw [halg] at hg
  have hmass : mean (fun x => (g x)^2) = mean f := root_second_moment hm f hf
  rw [hmass] at hg
  have hv : mean f - b^2 ≤ 8 * Real.exp (1/2) / m := by
    apply (le_div_iff₀ hm').2
    linarith only [hg,hp,hn]
  have hb : 0 ≤ b := av_nonneg fun _ => Real.sqrt_nonneg _
  have hf0 : 0 ≤ mean f := av_nonneg fun a => (hf a).1
  have hj : b^2 ≤ mean f := by
    have h0 : 0 ≤ mean (fun x => (s*(g x-b))^2) := av_nonneg fun _ => sq_nonneg _
    rw [halg,hmass] at h0
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hm').mp h0)
  have hb_le : b ≤ Real.sqrt (mean f) := (Real.le_sqrt hb hf0).mpr hj
  change |b - Real.sqrt (mean f)| ≤ _
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
  rw [sq_abs]
  nlinarith [Real.sq_sqrt hf0, mul_nonneg hb (sub_nonneg.mpr hb_le)]

end R3.RootEmpirical
