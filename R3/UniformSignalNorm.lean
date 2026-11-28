import R3.PosteriorCutoff

/-! Fourier algebra norm of the signal seen by a uniform posterior.
This is a ratio of two actual cardinalities in the cyclic group. -/
open Finset
open scoped BigOperators
namespace R3.UniformSignalNorm
open EntropyLevel Bernstein AdditivePath
variable {n : ℕ} [NeZero n]

private theorem coefficient_sum (f : ZMod n → ℂ) (r : ZMod n) :
    coefficients f r = (n:ℂ)⁻¹ * ∑ j, phase (-r) j * f j := by
  unfold coefficients
  rw [ZMod.dft_apply]
  apply congrArg ((n:ℂ)⁻¹ * ·)
  apply sum_congr rfl
  intro j _
  simp [phase, mul_comm r j,smul_eq_mul]

private theorem shifted_sum (f : ZMod n → ℂ) (r y : ZMod n) :
    (∑ j, phase (-r) j * f (j+y)) = (∑ j, phase (-r) j * f j) * phase r y := by
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ (fun j => ?_)
  simp only [Equiv.coe_addRight,phase_arg_add]
  have pair : phase (-r) y * phase r y = 1 := by rw [←phase_add]; simp [phase]
  calc
    _ = (phase (-r) j * f (j+y))*(phase (-r) y*phase r y) := by rw [pair,mul_one]
    _ = _ := by ring

theorem coefficients_signal (X : Finset (ZMod n)) (f : ZMod n → ℝ) (r : ZMod n) :
    coefficients (fun j => (signal X f j : ℂ)) r =
      coefficients (fun x => (f x:ℂ)) r * dirichlet X r / (X.card:ℂ) := by
  classical
  rw [coefficient_sum,coefficient_sum]
  have cast_signal (j : ZMod n) : (signal X f j : ℂ) = (∑ y ∈ X, (f (j+y):ℂ))/(X.card:ℂ) := by
    unfold signal
    rw [sum_coe_sort X (fun y => f (j+y))]
    push_cast
    rfl
  have inner : (∑ j, phase (-r) j*(signal X f j:ℂ)) =
      ((∑ j, phase (-r) j*(f j:ℂ))*(∑ y ∈ X, phase r y))/(X.card:ℂ) := by
    simp_rw [cast_signal,mul_div_assoc',mul_sum]
    rw [←sum_div,sum_comm]
    simp_rw [shifted_sum (fun j => (f j:ℂ))]
  rw [inner]
  have dx : (∑ y ∈ X, phase r y) = dirichlet X r := by simp [dirichlet,synth,phase,mul_comm r]
  rw [dx]
  ring

private theorem mark_energy (F : Finset (ZMod n)) :
    (n:ℝ) * (∑ r, ‖coefficients (fun x => (marked F x:ℂ)) r‖^2) = F.card := by
  classical
  have h := parseval (univ : Finset (ZMod n)) (coefficients (fun x => (marked F x:ℂ)))
  rw [reconstruct] at h
  rw [←h]
  have simpMark (x : ZMod n) : ‖(marked F x:ℂ)‖^2 = (if x ∈ F then (1:ℝ) else 0) := by
    by_cases hx : x ∈ F <;> simp [marked,hx]
  simp_rw [simpMark]
  simp

/-- No ambient group-size factor enters this upper bound. -/
theorem algebra_norm_sq (X F : Finset (ZMod n)) (hx : X.Nonempty) :
    (∑ r, ‖coefficients (fun j => (signal X (marked F) j:ℂ)) r‖)^2
      ≤ (F.card:ℝ)/X.card := by
  classical
  let a : ZMod n → ℝ := fun r => ‖coefficients (fun x => (marked F x:ℂ)) r‖
  let d : ZMod n → ℝ := fun r => ‖dirichlet X r‖
  have mt : 0 < (X.card:ℝ) := by exact_mod_cast hx.card_pos
  have hm : (n:ℝ)*(∑ r, a r^2) = F.card := mark_energy F
  have hd : ∑ r,d r^2 = (n:ℝ)*X.card := dirichlet_energy X
  have each (r : ZMod n) : ‖coefficients (fun j => (signal X (marked F) j:ℂ)) r‖ =
      (a r*d r)/(X.card:ℝ) := by
    rw [coefficients_signal, norm_div, norm_mul, Complex.norm_natCast]
  simp_rw [each]
  rw [←sum_div,div_pow,div_le_div_iff₀ (sq_pos_of_pos mt) mt]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod n)) a d
  rw [hd] at cs
  have product : (∑ r, a r^2)*((n:ℝ)*X.card) = (F.card:ℝ)*X.card := by
    rw [←hm]
    ring
  rw [product] at cs
  nlinarith only [mul_le_mul_of_nonneg_right cs mt.le]

end R3.UniformSignalNorm
