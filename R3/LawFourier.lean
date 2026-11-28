import R3.RealShiftLaw
import R3.ShortFrame

/-! # Fourier cutoff and phase drift for arbitrary real probability laws

The step is the physical translation by a random displacement. Consequently
the theorem includes any weighted posterior displacement and any preceding
adaptive history, without uniformising either source law.
-/
open Finset
namespace R3.LawFourier
open RealShiftLaw (Law)
open Bernstein (phase synth)
variable {n : ℕ} [NeZero n]
abbrev G (n : ℕ) := ZMod n

noncomputable def forward (p : Law (G n)) (f : G n → ℝ) (x : G n) : ℝ :=
  ∑ d, p.val d * f (x+d)

noncomputable def forwardC (p : Law (G n)) (f : G n → ℂ) (x : G n) : ℂ :=
  ∑ d, (p.val d : ℂ) * f (x+d)

noncomputable def steps (p : Law (G n)) : ℕ → (G n → ℝ) → G n → ℝ
  | 0, f => f
  | j+1, f => forward p (steps p j f)

noncomputable def stepsC (p : Law (G n)) : ℕ → (G n → ℂ) → G n → ℂ
  | 0, f => f
  | j+1, f => forwardC p (stepsC p j f)

noncomputable def symbol (p : Law (G n)) (r : G n) : ℂ :=
  Bohr.coeff p.val (EntropyLevel.frequency r)

noncomputable def detected (p : Law (G n)) : Finset (G n) :=
  univ.filter fun r => 1/2 ≤ ‖symbol p r‖

theorem steps_cast (p : Law (G n)) (j : ℕ) (f : G n → ℝ) (x : G n) :
    stepsC p j (fun y => (f y:ℂ)) x = ((steps p j f x:ℝ):ℂ) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp [steps,stepsC,forward,forwardC,ih,Complex.ofReal_sum]

theorem forward_synth (p : Law (G n)) (a : G n→ℂ) (x : G n) :
    forwardC p (synth univ a) x = synth univ (fun r => a r*symbol p r) x := by
  unfold forwardC synth
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  unfold symbol Bohr.coeff
  simp_rw [mul_sum,sum_mul,Bernstein.phase_arg_add]
  apply sum_congr rfl
  intro d _
  change (_:ℂ)*(a r*(phase r x*phase r d)) = (a r*((_:ℂ)*phase r d))*phase r x
  ring

theorem steps_synth (p : Law (G n)) (j : ℕ) (a : G n→ℂ) (x : G n) :
    stepsC p j (synth univ a) x = synth univ (fun r => a r*(symbol p r)^j) x := by
  induction j generalizing x with
  | zero => simp [stepsC]
  | succ j ih =>
    have h := funext ih
    rw [stepsC,h,forward_synth]
    simp only [pow_succ,mul_assoc]

theorem tail (p : Law (G n)) (k : ℕ) (f : G n → ℂ) (x : G n) :
    ‖stepsC p k f x - synth (detected p)
      (fun r => EntropyLevel.coefficients f r * (symbol p r)^k) x‖ ≤
        (1/2:ℝ)^k * ∑ r, ‖EntropyLevel.coefficients f r‖ := by
  classical
  let L := detected p
  let F := fun r => EntropyLevel.coefficients f r * (symbol p r)^k * phase r x
  have repr : stepsC p k f x = ∑ r,F r := by
    rw [←EntropyLevel.reconstruct f,steps_synth]
    rfl
  rw [repr]
  change ‖(∑ r,F r) - ∑ r ∈ L,F r‖ ≤ _
  rw [← sum_sdiff (subset_univ L) (f := F), add_sub_cancel_right]
  calc
    _ ≤ ∑ r ∈ univ \ L, ‖F r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ univ \ L, (1/2:ℝ)^k * ‖EntropyLevel.coefficients f r‖ := by
      apply sum_le_sum
      intro r hr
      have hlow : ‖symbol p r‖ ≤ 1/2 := by
        have h := (mem_sdiff.mp hr).2
        simp [L,detected] at h
        simpa only [one_div] using h.le
      dsimp [F]
      rw [norm_mul,norm_mul,norm_pow,Bernstein.phase_norm,mul_one,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlow _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => by positivity)

theorem steps_norm (p : Law (G n)) (k : ℕ) (f : G n → ℂ) {H : ℝ}
    (cap : ∀ x, ‖f x‖ ≤ H) (x : G n) : ‖stepsC p k f x‖ ≤ H := by
  induction k generalizing x with
  | zero => exact cap x
  | succ k ih =>
    unfold stepsC forwardC
    calc
      _ ≤ ∑ d, ‖(p.val d:ℂ) * stepsC p k f (x+d)‖ := norm_sum_le _ _
      _ ≤ ∑ d, p.val d*H := by
        apply sum_le_sum
        intro d _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nonneg d)]
        exact mul_le_mul_of_nonneg_left (ih _) (p.nonneg d)
      _ = H := by rw [←sum_mul,p.total,one_mul]

/-- Pointwise translation bound on any annihilator of the half spectrum
of the last probability kernel used k times. -/
theorem drift (p : Law (G n)) (k : ℕ) (f : G n → ℂ) (x b : G n)
    {ν H : ℝ} (hn : 0 ≤ ν) (hn1 : ν ≤ 1) (hH : 0 ≤ H) (cap : ∀ y, ‖f y‖ ≤ H)
    (hb : ∀ r ∈ detected p, ‖phase r b-1‖ ≤ ν) :
    let E := (1/2:ℝ)^k * ∑ r, ‖EntropyLevel.coefficients f r‖
    ‖stepsC p k f (x+b)-stepsC p k f x‖ ≤ 2*E+4*Real.pi*ν*(H+E) := by
  let P := synth (detected p) (fun r => EntropyLevel.coefficients f r*(symbol p r)^k)
  let F := stepsC p k f
  let E := (1/2:ℝ)^k*∑ r, ‖EntropyLevel.coefficients f r‖
  have ne : 0 ≤ E := by dsimp [E]; positivity
  have t (z) : ‖F z-P z‖ ≤ E := tail p k f z
  have v (z) : ‖P z-F z‖ ≤ E := by rw [norm_sub_rev]; exact t z
  have pc (z) : ‖P z‖ ≤ H+E := calc
    _ = ‖F z+(P z-F z)‖ := by congr 1; abel
    _ ≤ ‖F z‖+‖P z-F z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (steps_norm p k f cap z) (v z)
  have cb := CyclicCutoff.cyclic_bernstein (detected p) _ x b hn hn1 (add_nonneg hH ne) hb pc
  change ‖P (x+b)-P x‖ ≤ _ at cb
  change ‖F (x+b)-F x‖ ≤ _
  calc
    _ = ‖((F (x+b)-P (x+b))+(P (x+b)-P x))+(P x-F x)‖ := by congr 1; abel
    _ ≤ ‖F (x+b)-P (x+b)‖+‖P (x+b)-P x‖+‖P x-F x‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by change _ ≤ 2*E+4*Real.pi*ν*(H+E); linarith [t (x+b),v x]

theorem drift_real (p : Law (G n)) (k : ℕ) (f : G n → ℝ) (x b : G n)
    {ν : ℝ} (hn : 0 ≤ ν) (hn1 : ν ≤ 1) (h0 : ∀ y,0 ≤ f y) (h1 : ∀ y,f y ≤ 1)
    (hb : ∀ r ∈ detected p, ‖phase r b-1‖ ≤ ν) :
    let E := (1/2:ℝ)^k*∑ r, ‖EntropyLevel.coefficients (fun y => (f y:ℂ)) r‖
    steps p k f x - (2*E+4*Real.pi*ν*(1+E)) ≤ steps p k f (x+b) := by
  have ht y : ‖(f y:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h0 y)]; exact h1 y
  have h := drift p k (fun y => (f y:ℂ)) x b hn hn1 zero_le_one ht hb
  simp only [steps_cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).1]

end R3.LawFourier
