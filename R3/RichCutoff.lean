import R3.RichMarkCost
import R3.UniformSignalNorm
import R3.LawFourier

/-! Explicit Fourier horizon for the mark seen in a rich extraction. The
same horizon may be prescribed before the inner/outer pair is selected. -/
open Finset
namespace R3.UniformRichLens
open AdditivePath (signal)
open EntropyLevel (coefficients marked horizon horizon_spec)
open RichExtraction RichOrders
variable {n : ℕ} [NeZero n]

theorem uniform_forward_eq (X : Finset (ZMod n)) (hx : X.Nonempty) (f : ZMod n → ℝ) :
    LawFourier.forward (RealShiftLaw.uniform X hx) f = signal X f := by
  funext j
  change (∑ x, Bohr.uniform X x * f (j+x)) = _
  rw [EntropyLevel.uniform_expect]
  unfold Posterior.average signal
  rw [sum_coe_sort X (fun x => f (j+x))]

noncomputable def fixedHorizon (gap : ℝ) : ℕ :=
  horizon (1/512) (6*Real.exp (max 0 gap))

theorem fixedHorizon_spec {φ gap : ℝ} (hn : 0 ≤ φ) (bound : φ^2 ≤ 32*Real.exp gap) :
    0 < fixedHorizon gap ∧
    (fixedHorizon gap:ℝ) < 1+(Real.log 6144+max 0 gap)/Real.log 2 ∧
    (1/2:ℝ)^(fixedHorizon gap)*φ ≤ 1/1024 := by
  let A := 6*Real.exp (max 0 gap)
  have hp : 1 ≤ Real.exp (max 0 gap) := Real.one_le_exp (le_max_left _ _)
  have hx : Real.exp gap ≤ Real.exp (max 0 gap) := Real.exp_le_exp.mpr (le_max_right _ _)
  have lim : φ ≤ A := by
    change φ ≤ 6*Real.exp (max 0 gap)
    nlinarith only [bound,hx,hp,mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos (max 0 gap)).le,
      sq_nonneg (φ-6*Real.exp (max 0 gap))]
  have big : (1/512:ℝ) ≤ A := by dsimp [A]; linarith
  obtain ⟨k0,dec,size⟩ := horizon_spec (by norm_num : 0<(1/512:ℝ)) big
  refine ⟨k0,?_,?_⟩
  · change (fixedHorizon gap:ℝ) < 1+Real.log (2*A/(1/512))/Real.log 2 at size
    have arg : 2*A/(1/512) = 6144*Real.exp (max 0 gap) := by dsimp [A]; ring
    simpa only [arg,Real.log_mul (by norm_num : (6144:ℝ)≠0) (Real.exp_pos _).ne',
      Real.log_exp] using size
  · have ds : A ≤ ((1/512)/2:ℝ)*2^(fixedHorizon gap) := dec
    have pos : 0 < (2:ℝ)^(fixedHorizon gap) := by positivity
    rw [one_div,inv_pow,←div_eq_inv_mul,div_le_iff₀ pos]
    linarith

/-- The cyclic posterior's exact test satisfies the fixed cutoff. -/
theorem actual_cutoff (T X : Finset (ZMod n)) (B : ZMod n → ℝ) (k : ℕ) {W : ℝ}
    (hk : 1 ≤ k) (hw : 0 < W) (ht : T.Nonempty) (hx : X.Nonempty)
    (hb : ∀ z, 0 ≤ B z) (mb : mass B=1)
    (cx : 1/(X.card:ℝ) ≤ 16*(1/partition k T B)) :
    let gap := ((k:ℝ)+1)*(Real.log (W/(T.card:ℝ))-
      MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B))
    let f := LawFourier.forward (RealShiftLaw.uniform X hx) (marked (mark T B k W))
    0 < fixedHorizon gap ∧
      (fixedHorizon gap:ℝ) < 1+(Real.log 6144+max 0 gap)/Real.log 2 ∧
      (1/2:ℝ)^(fixedHorizon gap)*(∑ r, ‖coefficients (fun x => (f x:ℂ)) r‖) ≤ 1/1024 := by
  dsimp only
  rw [uniform_forward_eq]
  exact fixedHorizon_spec (sum_nonneg fun r _ => norm_nonneg _) <|
    (UniformSignalNorm.algebra_norm_sq X _ hx).trans (mark_ratio T X B k hk hw ht hx hb mb cx)

end R3.UniformRichLens
