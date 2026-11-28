import R3.GuardedPaidDecision

/-! The actual measured maximum of a discarded source contracts without
integer rounding. After at most ceiling(1/δ) rejections no auxiliary law
can put it in a new bin above height 2. -/
open Finset
namespace R3.UniformRichLens
open RichExtraction
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def peakHeight (W : ℝ) (f : G→ℝ) :=
  Real.log (max 1 (univ.sup' univ_nonempty fun z => W*f z))

theorem peakHeight_nonneg (W : ℝ) (f : G→ℝ) : 0≤peakHeight W f :=
  Real.log_nonneg (le_max_left _ _)

theorem below_peak (W : ℝ) (f : G→ℝ) (z : G) : W*f z≤Real.exp (peakHeight W f) := by
  rw [peakHeight,Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact (le_sup' (fun z:G => W*f z) (mem_univ z)).trans (le_max_right _ _)

theorem bound_height (W : ℝ) (f : G→ℝ) {h : ℝ} (h0 : 0≤h)
    (cap : ∀ z,W*f z≤Real.exp h) : peakHeight W f ≤ h := by
  have l : (max 1 (univ.sup' univ_nonempty fun z => W*f z)) ≤ Real.exp h := by
    apply max_le (Real.one_le_exp h0)
    apply sup'_le
    exact fun z _ => cap z
  simpa only [peakHeight,Real.log_exp] using
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) l

/-- This is a bound on the peak after smoothing the original source by
the actual priors. The laws of the intermediate auxiliaries are free to
change. Only the last one appears, and it is quantified universally. -/
theorem physical_reset_limit (W L δ : ℝ) (source : G→ℝ) (prior : ℕ→RealShiftLaw.Law G)
    {m : ℕ} (w0 : 0<W) (L1 : 1≤L) (power : 1≤(m:ℝ)*δ)
    (initial : ∀ z,W*conv source (prior 0).val z≤Real.exp (2*L))
    (reject : ∀ i<m, ∀ z,W*conv source (prior (i+1)).val z ≤ Real.exp
      (peakHeight W (conv source (prior i).val)*L^(-δ))) :
    ∀ (aux : RealShiftLaw.Law G) (y : G) {j : ℝ}, Real.exp j ≤
      W*conv (conv source (prior m).val) aux.val y → j≤2 := by
  let K := fun i => peakHeight W (conv source (prior i).val)
  let s := L^(-δ)
  have lp : 0<L := by linarith only [L1]
  have sp : 0≤s := Real.rpow_nonneg lp.le _
  have peak (i : ℕ) (hi : i≤m) : K i ≤ 2*L*s^i := by
    induction i with
    | zero => simpa only [pow_zero,mul_one] using bound_height W _ (by linarith only [lp]) initial
    | succ i ih =>
      have prev := ih (by omega)
      have step := bound_height W _ (mul_nonneg (peakHeight_nonneg W _) sp) (reject i (by omega))
      change K (i+1)≤K i*s at step
      exact step.trans ((mul_le_mul_of_nonneg_right prev sp).trans_eq (by rw [pow_succ]; ring))
  have c := peak m le_rfl
  have exactPow : 2*L*s^m = 2*L^(1-δ*(m:ℝ)) := by
    dsimp [s]
    rw [←Real.rpow_mul_natCast lp.le, show 1-δ*(m:ℝ)=1+(-δ)*(m:ℝ) by ring,
      Real.rpow_add lp,Real.rpow_one]
    ring
  rw [exactPow] at c
  have one := Real.rpow_le_rpow_of_exponent_le L1 (show 1-δ*(m:ℝ)≤0 by nlinarith only [power])
  rw [Real.rpow_zero] at one
  have cm : K m≤2 := by linarith only [c,one]
  intro aux y j hit
  have b (z : G) : conv source (prior m).val z ≤ Real.exp (K m)/W :=
    (le_div_iff₀ w0).2 (by simpa [K,mul_comm] using below_peak W (conv source (prior m).val) z)
  have out := (le_div_iff₀ w0).1 (cap_conv _ aux.val _ b aux.nonneg aux.total y)
  have exp : Real.exp j≤Real.exp (K m) := hit.trans (by simpa only [mul_comm W] using out)
  exact (Real.exp_le_exp.mp exp).trans cm

end R3.UniformRichLens
