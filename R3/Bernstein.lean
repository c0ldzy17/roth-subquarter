import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Finite Fourier reproducing kernels on a cyclic group -/

open Finset Complex
open scoped BigOperators
namespace R3.Bernstein

variable {q : ℕ} [NeZero q]

/-- The canonical perfect pairing of a cyclic group with its frequency group. -/
noncomputable def phase (a x : ZMod q) : ℂ := ZMod.stdAddChar (a*x)

theorem phase_add (a b x : ZMod q) : phase (a+b) x = phase a x * phase b x := by
  simp only [phase, add_mul, AddChar.map_add_eq_mul]

theorem phase_arg_add (a x y : ZMod q) : phase a (x+y) = phase a x * phase a y := by
  simp only [phase, mul_add, AddChar.map_add_eq_mul]

theorem phase_neg (a x : ZMod q) : phase (-a) x = starRingEnd ℂ (phase a x) := by
  simp only [phase, neg_mul, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem phase_norm (a x : ZMod q) : ‖phase a x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

theorem orthogonal (a b : ZMod q) :
    ∑ x, phase a x * starRingEnd ℂ (phase b x) = if a=b then (q:ℂ) else 0 := by
  simp_rw [← phase_neg, ← phase_add, ← sub_eq_add_neg, phase]
  split_ifs with hab
  · simp [hab, AddChar.map_zero_eq_one, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr hab))

/-- A finite Fourier polynomial; its coefficients outside T are ignored. -/
noncomputable def synth (T : Finset (ZMod q)) (a : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ∑ s ∈ T, a s * phase s x

theorem parseval (T : Finset (ZMod q)) (a : ZMod q → ℂ) :
    ∑ x, ‖synth T a x‖^2 = (q:ℝ) * ∑ s ∈ T, ‖a s‖^2 := by
  classical
  have hp (x : ZMod q) : (↑(‖synth T a x‖^2):ℂ) =
      ∑ s ∈ T, ∑ r ∈ T, (a s * starRingEnd ℂ (a r)) *
        (phase s x * starRingEnd ℂ (phase r x)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    unfold synth
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro r _
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [hp]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,s]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orthogonal]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro s hs
  simp [hs, Complex.sq_norm, Complex.mul_conj, mul_comm]

/-- Unnormalized Dirichlet kernel. -/
noncomputable def dirichlet (T : Finset (ZMod q)) : ZMod q → ℂ := synth T (fun _ => 1)

theorem dirichlet_energy (T : Finset (ZMod q)) :
    ∑ x, ‖dirichlet T x‖^2 = (q:ℝ)*T.card := by
  simpa [dirichlet] using parseval T (fun _ => 1)

theorem dirichlet_drift (T : Finset (ZMod q)) (b x : ZMod q) :
    dirichlet T (x+b) - dirichlet T x = synth T (fun r => phase r b - 1) x := by
  simp only [dirichlet, synth, one_mul, ← sum_sub_distrib, phase_arg_add]
  apply sum_congr rfl
  intro r _
  ring

theorem dirichlet_drift_energy (T : Finset (ZMod q)) (b : ZMod q) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ r ∈ T, ‖phase r b-1‖ ≤ e) :
    ∑ x, ‖dirichlet T (x+b)-dirichlet T x‖^2 ≤ (q:ℝ)*T.card*e^2 := by
  simp_rw [dirichlet_drift]
  rw [parseval, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _r ∈ T, e^2 := sum_le_sum fun r hr => (sq_le_sq₀ (norm_nonneg _) he).2 (h r hr)
    _ = _ := by simp

/-- The product of two Dirichlet kernels. Its multiplier is constant on
every frequency whose translate of S lies inside T. -/
noncomputable def pad (S T : Finset (ZMod q)) (x : ZMod q) : ℂ :=
  dirichlet T x * starRingEnd ℂ (dirichlet S x)

theorem pad_coefficient (S T : Finset (ZMod q)) (r : ZMod q)
    (hp : ∀ s ∈ S, r+s ∈ T) :
    ∑ x, pad S T x * starRingEnd ℂ (phase r x) = (q:ℂ)*S.card := by
  classical
  have hpt (x : ZMod q) : pad S T x * starRingEnd ℂ (phase r x) =
      ∑ s ∈ S, ∑ l ∈ T, phase l x * starRingEnd ℂ (phase (r+s) x) := by
    simp only [pad, dirichlet, synth, one_mul, map_sum, phase_add, map_mul, sum_mul, mul_sum]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro l _
    ring
  simp_rw [hpt]
  rw [sum_comm]
  conv_lhs => enter [2,s]; rw [sum_comm]
  simp_rw [orthogonal]
  calc
    _ = ∑ _s ∈ S, (q:ℂ) := by
      apply sum_congr rfl
      intro s hs
      simp [hp s hs]
    _ = _ := by simp [mul_comm]

theorem phase_arg_sub (r x y : ZMod q) : phase r (x-y) = phase r x * starRingEnd ℂ (phase r y) := by
  rw [sub_eq_add_neg, phase_arg_add]
  have h : phase r (-y) = phase (-r) y := by simp [phase]
  rw [h, phase_neg]

theorem reproduce (S T L : Finset (ZMod q)) (a : ZMod q → ℂ)
    (hp : ∀ r ∈ L, ∀ s ∈ S, r+s ∈ T) (x : ZMod q) :
    ∑ y, synth L a (x-y)*pad S T y = (q:ℂ)*S.card*synth L a x := by
  classical
  simp only [synth, sum_mul, phase_arg_sub]
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro r hr
  have e (y : ZMod q) : a r * (phase r x * starRingEnd ℂ (phase r y)) * pad S T y =
      (a r*phase r x)*(pad S T y*starRingEnd ℂ (phase r y)) := by ring
  simp_rw [e]
  rw [← Finset.mul_sum, pad_coefficient S T r (hp r hr)]
  ring

theorem dirichlet_shift_energy (T : Finset (ZMod q)) (b : ZMod q) :
    ∑ x, ‖dirichlet T (x+b)‖^2 = (q:ℝ)*T.card := by
  rw [←dirichlet_energy T]
  exact Equiv.sum_comp (Equiv.addRight b) (fun x => ‖dirichlet T x‖^2)

theorem pad_translation (S T : Finset (ZMod q)) (b : ZMod q) {e : ℝ} (he : 0 ≤ e)
    (hS : ∀ s ∈ S, ‖phase s b-1‖ ≤ e) (hT : ∀ r ∈ T, ‖phase r b-1‖ ≤ e) :
    ∑ x, ‖pad S T (x+b)-pad S T x‖ ≤
      2*(q:ℝ)*Real.sqrt (T.card:ℝ)*Real.sqrt (S.card:ℝ)*e := by
  have pt (x : ZMod q) : ‖pad S T (x+b)-pad S T x‖ ≤
      ‖dirichlet T (x+b)-dirichlet T x‖ * ‖dirichlet S (x+b)‖ +
      ‖dirichlet T x‖ * ‖dirichlet S (x+b)-dirichlet S x‖ := by
    have heq : pad S T (x+b)-pad S T x =
        (dirichlet T (x+b)-dirichlet T x)*starRingEnd ℂ (dirichlet S (x+b)) +
        dirichlet T x*starRingEnd ℂ (dirichlet S (x+b)-dirichlet S x) := by
      simp only [pad, map_sub]
      ring
    rw [heq]
    simpa only [norm_mul, Complex.norm_conj] using norm_add_le
      ((dirichlet T (x+b)-dirichlet T x)*starRingEnd ℂ (dirichlet S (x+b)))
      (dirichlet T x*starRingEnd ℂ (dirichlet S (x+b)-dirichlet S x))
  have sumprod := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pt x)
  rw [sum_add_distrib] at sumprod
  have h₁ := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => ‖dirichlet T (x+b)-dirichlet T x‖)
    (fun x => ‖dirichlet S (x+b)‖)
  have h₂ := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => ‖dirichlet T x‖)
    (fun x => ‖dirichlet S (x+b)-dirichlet S x‖)
  rw [dirichlet_shift_energy] at h₁
  rw [dirichlet_energy] at h₂
  have hf1 := h₁.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (dirichlet_drift_energy T b he hT)) (Real.sqrt_nonneg _))
  have hf2 := h₂.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (dirichlet_drift_energy S b he hS)) (Real.sqrt_nonneg _))
  refine (sumprod.trans (add_le_add hf1 hf2)).trans_eq ?_
  simp_rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg _)),
    Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq he]
  have hq := Real.sq_sqrt (Nat.cast_nonneg q : 0 ≤ (q:ℝ))
  ring_nf
  rw [hq]
  ring


/-- A finite Bernstein inequality from padding the frequency support. When
S,T are intervals whose widths are comparable, the constant is absolute. -/
theorem padded_bernstein (S T L : Finset (ZMod q)) (a : ZMod q → ℂ) (b x : ZMod q)
    {e H C : ℝ} (he : 0 ≤ e) (hH : 0 ≤ H) (hC : 0 ≤ C) (hne : S.Nonempty)
    (hp : ∀ r ∈ L, ∀ s ∈ S, r+s ∈ T)
    (hS : ∀ s ∈ S, ‖phase s b-1‖ ≤ e) (hT : ∀ r ∈ T, ‖phase r b-1‖ ≤ e)
    (hsize : (T.card:ℝ) ≤ C^2 * S.card)
    (hbound : ∀ y, ‖synth L a y‖ ≤ H) :
    ‖synth L a (x+b)-synth L a x‖ ≤ 2*C*e*H := by
  classical
  let P := synth L a
  have sh : (∑ y, P (x-y)*pad S T (y+b)) = ∑ y, P (x+b-y)*pad S T y := by
    have h := Equiv.sum_comp (Equiv.addRight b) (fun y => P (x+b-y)*pad S T y)
    simpa only [Equiv.coe_addRight, add_sub_add_right_eq_sub] using h
  have ident : (∑ y, P (x-y)*(pad S T (y+b)-pad S T y)) =
      (q:ℂ)*S.card*(P (x+b)-P x) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sh, show (∑ y, P (x+b-y)*pad S T y) = _ from reproduce S T L a hp (x+b),
      show (∑ y, P (x-y)*pad S T y) = _ from reproduce S T L a hp x]
  have hl : ‖∑ y, P (x-y)*(pad S T (y+b)-pad S T y)‖ ≤
      H*(2*(q:ℝ)*Real.sqrt (T.card:ℝ)*Real.sqrt (S.card:ℝ)*e) := by
    calc
      _ ≤ ∑ y, ‖P (x-y)*(pad S T (y+b)-pad S T y)‖ := norm_sum_le _ _
      _ ≤ ∑ y, H*‖pad S T (y+b)-pad S T y‖ := by
        apply sum_le_sum
        intro y _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (pad_translation S T b he hS hT) hH
  rw [ident] at hl
  simp only [norm_mul, Complex.norm_natCast] at hl
  have hcs : Real.sqrt (T.card:ℝ) ≤ C*Real.sqrt (S.card:ℝ) := by
    simpa [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] using Real.sqrt_le_sqrt hsize
  have hh := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2*(q:ℝ)*Real.sqrt (S.card:ℝ)*e*H)
  have hs2 : Real.sqrt (S.card:ℝ)^2 = S.card := Real.sq_sqrt (Nat.cast_nonneg _)
  have rhs : H*(2*(q:ℝ)*Real.sqrt (T.card:ℝ)*Real.sqrt (S.card:ℝ)*e) ≤
      (q:ℝ)*S.card*(2*C*e*H) := by
    calc
      _ = (2*(q:ℝ)*Real.sqrt (S.card:ℝ)*e*H)*Real.sqrt (T.card:ℝ) := by ring
      _ ≤ _ := hh
      _ = (q:ℝ)*S.card*(2*C*e*H) := by
        calc
          _ = (q:ℝ) * (Real.sqrt (S.card:ℝ))^2 * (2*C*e*H) := by ring
          _ = _ := by rw [hs2]
  have hd : 0 < (q:ℝ)*(S.card:ℝ) :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) (by exact_mod_cast hne.card_pos)
  exact (mul_le_mul_iff_right₀ hd).mp (hl.trans rhs)


end R3.Bernstein
