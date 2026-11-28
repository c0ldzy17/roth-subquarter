import R3.ModerateHorizon
import R3.RichDyadicPrice
import R3.ModerateErrorScale

/-! The source Fourier horizon and the dyadic transfer depth at the exact
moderate precision, uniformly over the source and marked set. -/
namespace R3.ModeratePhysicalPrice
open WeightedWindow UniformRichLens ModerateTrial
variable {n : ℕ} [NeZero n]

theorem dyadic_compare {a e s : ℝ} (he : 0<e) (hs : 0≤s)
    (ha : max 1 a/e ≤ Real.exp s) : Nat.clog 2 (cutoff a e) ≤ batches s := by
  apply Nat.clog_mono_right
  unfold cutoff limitK EntropyLevel.horizon
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log (by have := le_max_left (1:ℝ) a; positivity)
  rw [max_eq_right hs]
  have ex : 1 ≤ Real.exp s := Real.one_le_exp hs
  rw [max_eq_right (by linarith : 1≤6*Real.exp s)]
  calc
    2*(32*max 1 a)/e = 64*(max 1 a/e) := by ring
    _ ≤ 64*Real.exp s := by gcongr
    _ ≤ 2*(32*(6*Real.exp s))/(1/32) := by linarith

omit [NeZero n] in
theorem signal_exp (A H : Finset (ZMod n)) {X : ℝ} (hx : 2≤X)
    (size : (H.card:ℝ)/A.card ≤ 2*Real.exp X) :
    max 1 (Real.sqrt ((H.card:ℝ)/A.card)) ≤ Real.exp X := by
  have ex : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  apply max_le (by linarith)
  apply (Real.sqrt_le_left (Real.exp_nonneg X)).mpr
  exact size.trans (by nlinarith only [mul_le_mul_of_nonneg_right ex (Real.exp_nonneg X)])

theorem amplitude_error {X a E u e : ℝ} (hx : 1≤X) (hu : 0≤u) (hE : 0≤E) (he : 0<e)
    (ampl : max 1 a ≤ Real.exp X) (acc : 1/e ≤ E*(1+Real.log X)*X^u) :
    max 1 a/e ≤ Real.exp ((2+E+u)*X) := by
  have xp : 0<X := by linarith
  have l : 1+Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos xp]
  have ll : 0≤Real.log X := Real.log_nonneg hx
  have ee : E ≤ Real.exp (E*X) :=
    (by linarith [Real.add_one_le_exp E] : E≤Real.exp E).trans
      (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hx hE]))
  have eX : 1+Real.log X ≤ Real.exp X := l.trans (by linarith [Real.add_one_le_exp X])
  have pw : X^u ≤ Real.exp (X*u) := by
    rw [Real.rpow_def_of_pos xp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hu)
  calc
    max 1 a/e = max 1 a*(1/e) := by ring
    _ ≤ Real.exp X*(E*(1+Real.log X)*X^u) :=
      mul_le_mul ampl acc (by positivity) (Real.exp_nonneg _)
    _ ≤ Real.exp X*(Real.exp (E*X)*Real.exp X*Real.exp (X*u)) := by gcongr
    _ = _ := by
      rw [show (2+E+u)*X = X+(E*X+X+X*u) by ring]
      simp only [Real.exp_add]

theorem time_scale (A H : Finset (ZMod n)) {X E u e : ℝ}
    (hx : 2≤X) (hu : 0≤u) (hE : 0≤E) (he : 0<e)
    (size : (H.card:ℝ)/A.card ≤ 2*Real.exp X)
    (acc : 1/e ≤ E*(1+Real.log X)*X^u) :
    ((2^time A H e:ℕ):ℝ) ≤ 32*(3+E+u)*X ∧
    (time A H e:ℝ)+1 ≤ (14*(1+Real.log (4+E+u)))*(1+Real.log X) := by
  let S := (2+E+u)*X
  have x1 : 1≤X := by linarith
  have xp : 0<X := by linarith
  have S0 : 0≤S := by dsimp [S]; positivity
  have cmp := dyadic_compare he S0 (amplitude_error x1 hu hE he (signal_exp A H hx size) acc)
  change time A H e ≤ batches S at cmp
  have ⟨hp,hb⟩ := dyadic_price S
  rw [max_eq_right S0] at hp hb
  have kpow : ((2^time A H e:ℕ):ℝ) ≤ ((2^batches S:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) cmp)
  have bound : 2+S ≤ (4+E+u)*X := by dsimp [S]; nlinarith
  have lg := Real.log_le_log (by positivity : 0<2+S) bound
  have ck : 0<4+E+u := by linarith
  rw [Real.log_mul ck.ne' xp.ne'] at lg
  have l0 := Real.log_nonneg x1
  have c0 := Real.log_nonneg (show 1≤4+E+u by linarith)
  have cb : (time A H e:ℝ)≤batches S := by exact_mod_cast cmp
  constructor
  · apply kpow.trans (hp.trans ?_)
    dsimp [S]; nlinarith
  · nlinarith only [lg,cb,hb,l0,c0,mul_nonneg c0 l0]

end R3.ModeratePhysicalPrice
