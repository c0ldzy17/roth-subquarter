import R3.ModerateTrial
import R3.RichCutoff

/-! One Fourier horizon for an entire sequence of moderate trials. Only
the original cardinalities enter, regardless of previous windows or shifts. -/
open Finset
namespace R3.ModerateTrial
open RealShiftLaw LawFourier WeightedWindow EntropyLevel Bernstein
variable {n : ℕ} [NeZero n]

private theorem coefficient_sum (f : ZMod n → ℂ) (r : ZMod n) :
    coefficients f r = (n:ℂ)⁻¹ * ∑ j, phase (-r) j * f j := by
  unfold coefficients
  rw [ZMod.dft_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [phase,mul_comm r j,smul_eq_mul]

private theorem coeff_shift (f : ZMod n→ℂ) (r y : ZMod n) :
    coefficients (fun j => f (j+y)) r = coefficients f r * phase r y := by
  rw [coefficient_sum,coefficient_sum,mul_assoc]
  congr 1
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ (fun j => ?_)
  simp only [Equiv.coe_addRight,phase_arg_add]
  have pair : phase (-r) y * phase r y = 1 := by rw [←phase_add]; simp [phase]
  calc
    _ = (phase (-r) j*f (j+y))*(phase (-r) y*phase r y) := by rw [pair,mul_one]
    _ = _ := by ring

private theorem coeff_forward (p : Law (ZMod n)) (f : ZMod n→ℝ) (r : ZMod n) :
    coefficients (fun x => (forward p f x:ℂ)) r =
      ∑ y, (p.val y:ℂ)*coefficients (fun x => (f (x+y):ℂ)) r := by
  simp only [coefficient_sum,forward,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro j _
  ring

theorem algebra_contract (p u : Law (ZMod n)) (H : Finset (ZMod n)) :
    alg (u.smooth p) H ≤ alg u H := by
  let f := forward u (marked H)
  unfold alg
  simp only [forward_smooth]
  apply sum_le_sum
  intro r _
  change ‖coefficients (fun x => (forward p f x:ℂ)) r‖ ≤ ‖coefficients (fun x => (f x:ℂ)) r‖
  rw [coeff_forward]
  simp_rw [coeff_shift (fun x => (f x:ℂ))]
  calc
    _ ≤ ∑ y, ‖(p.val y:ℂ)*(coefficients (fun x => (f x:ℂ)) r*phase r y)‖ := norm_sum_le _ _
    _ = _ := by simp [phase,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nonneg _),←sum_mul,p.total]

theorem algebra_sq (A H : Finset (ZMod n)) (ha : A.Nonempty) (p : Law (ZMod n)) :
    (alg ((uniform A ha).smooth p) H)^2 ≤ (H.card:ℝ)/A.card := by
  have lo : 0 ≤ alg ((uniform A ha).smooth p) H := sum_nonneg (fun _ _ => norm_nonneg _)
  have cmp := algebra_contract p (uniform A ha) H
  refine (pow_le_pow_left₀ lo cmp 2).trans ?_
  unfold alg
  rw [UniformRichLens.uniform_forward_eq]
  exact UniformSignalNorm.algebra_norm_sq A H ha

noncomputable def time (A H : Finset (ZMod n)) (e : ℝ) : ℕ :=
  Nat.clog 2 (cutoff (Real.sqrt ((H.card:ℝ)/A.card)) e)

/-- Every trial, on any translate of the original mark, uses at most the
single dyadic time fixed before choosing an anchor. -/
theorem fixed_cutoff (A H F : Finset (ZMod n)) (ha : A.Nonempty) (p : Law (ZMod n))
    {e : ℝ} (he : 0<e) (same : F.card=H.card) :
    cutoff (alg ((uniform A ha).smooth p) F) e ≤ 2^time A H e := by
  have h := algebra_sq A F ha p
  rw [same] at h
  have cmp : alg ((uniform A ha).smooth p) F ≤ Real.sqrt ((H.card:ℝ)/A.card) :=
    (Real.le_sqrt_of_sq_le h)
  apply le_trans _ (Nat.le_pow_clog (by decide : 1<2) _)
  unfold cutoff horizon
  apply Nat.ceil_mono
  gcongr

end R3.ModerateTrial
