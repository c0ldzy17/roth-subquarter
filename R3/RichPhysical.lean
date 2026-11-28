import R3.RichDecision
import R3.RichOrders
import R3.PhysicalIteration
import R3.LocalScale

/-! A rich branch for the geometric state of the arithmetic run. The
arithmetic parent and its prepared seed may be different charts. -/
open Finset
open scoped BigOperators
namespace R3.RichPhysical
open RichExtraction RichRestart RichOrders PhysicalChart ReachableArithmetic
variable {n : ℕ} [NeZero n]

theorem uniform_mask (V : Finset (ZMod n)) :
    normalize (mask V) = Bohr.uniform V := by
  classical
  funext x
  by_cases hx : x ∈ V <;> simp [RichExtraction.normalize, mass_mask, mask, Bohr.uniform, hx, one_div]

/-- The exact measured peak in the seed's normalization equals the density
on the actual recentered chart divided by the seed density. -/
theorem peak_ratio (a : State n) (B : Frame n) (x : ZMod n) :
    (a.frame.window.card:ℝ)*conv (normalize (mask a.A)) (normalize (mask B.window)) x =
      (((CyclicExtremizer.restrictAt a.A B.window x).card : ℝ)/B.window.card)/a.density := by
  rw [uniform_mask,uniform_mask,PeakRestriction.peak_eq_count]
  unfold State.density
  have a0 : 0 < (a.A.card:ℝ) := by exact_mod_cast a.live.card_pos
  have b0 : 0 < (B.window.card:ℝ) := by exact_mod_cast B.window_nonempty.card_pos
  have w0 : 0 < (a.frame.window.card:ℝ) := by exact_mod_cast a.frame.window_nonempty.card_pos
  field_simp [a0.ne',b0.ne',w0.ne']

omit [NeZero n] in
/-- The logarithmic width of an actual frame records its frequency count as
well as the geometric radius. The two measured multiplicative losses add. -/
theorem width_from_ratios (B V : Frame n) {u v : ℝ}
    (rank : (2+(V.rank:ℝ))/(2+(B.rank:ℝ)) ≤ Real.exp u)
    (rad : B.radius/V.radius ≤ Real.exp v) :
    V.logWidth ≤ B.logWidth + u + v := by
  have b : (0:ℝ)<2+B.rank := by positivity
  have w : (0:ℝ)<2+V.rank := by positivity
  have hr := Real.log_le_log (div_pos w b) rank
  have hs := Real.log_le_log (div_pos B.radius_pos V.radius_pos) rad
  rw [Real.log_div w.ne' b.ne', Real.log_exp] at hr
  rw [Real.log_div B.radius_pos.ne' V.radius_pos.ne', Real.log_exp] at hs
  unfold Frame.logWidth
  rw [Real.log_div w.ne' V.radius_pos.ne', Real.log_div b.ne' B.radius_pos.ne']
  linarith

/-- Transport the peak of a translated, retained seed to the *parent*
arithmetic source at a specified translated center. -/
theorem parent_peak (parent seed : State n) (B : Frame n) (x shift : ZMod n) {θ : ℝ}
    (retain : θ*parent.density ≤ seed.density)
    (embed : ∀ y ∈ seed.A, y+shift ∈ parent.A) :
    θ*((seed.frame.window.card:ℝ)*conv (normalize (mask seed.A)) (normalize (mask B.window)) x) ≤
      (parent.frame.window.card:ℝ)*
        conv (normalize (mask parent.A)) (normalize (mask B.window)) (x+shift) := by
  have sub : CyclicExtremizer.restrictAt seed.A B.window x ⊆
      CyclicExtremizer.restrictAt parent.A B.window (x+shift) := by
    intro y hy
    obtain ⟨hB,hA⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hB,by
      simpa only [add_right_comm x y shift] using embed (x+y) hA⟩
  rw [peak_ratio,peak_ratio]
  have bb : 0 < (B.window.card:ℝ) := by exact_mod_cast B.window_nonempty.card_pos
  have cc : ((CyclicExtremizer.restrictAt seed.A B.window x).card:ℝ) ≤
      (CyclicExtremizer.restrictAt parent.A B.window (x+shift)).card := by
    exact_mod_cast Finset.card_le_card sub
  have origin := mul_le_mul_of_nonneg_right retain
    (show 0 ≤ ((CyclicExtremizer.restrictAt seed.A B.window x).card:ℝ) by positivity)
  have enlarged := mul_le_mul_of_nonneg_right cc seed.density_pos.le
  have base : θ*((CyclicExtremizer.restrictAt seed.A B.window x).card/seed.density) ≤
      (CyclicExtremizer.restrictAt parent.A B.window (x+shift)).card/parent.density := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ seed.density_pos parent.density_pos).mpr
    nlinarith only [origin,enlarged]
  calc
    _ = (θ*((CyclicExtremizer.restrictAt seed.A B.window x).card/seed.density))/B.window.card := by ring
    _ ≤ _ := div_le_div_of_nonneg_right base bb.le
    _ = _ := by ring

private theorem conv_zero (f : ZMod n → ℝ) (x : ZMod n) :
    conv f (Bohr.uniform ({0} : Finset (ZMod n))) x = f x := by
  rw [conv_comm]
  simp [conv,Bohr.uniform]

/-- Acceptance produces the exact measured input of the arithmetic iteration
on its *original* parent; rejection keeps the specified next-order energy
of the real source after convolving with the measured window. -/
theorem measured_or_restart (parent seed : State n) (B : Frame n) (prior aux : ZMod n → ℝ)
    (shift : ZMod n) (embed : ∀ y ∈ seed.A, y+shift ∈ parent.A)
    {θ C P cap j t d γ ε : ℝ} {k : ℕ}
    (hp : ∀ z, 0 ≤ prior z) (mp : mass prior=1)
    (hθ : 0 < θ) (hC : 0 ≤ C) (hγ : 0 < γ) (cap0 : 0 ≤ cap)
    (retained : θ * parent.density ≤ seed.density)
    (strength_floor : γ ≤ d*j-Real.log 32+Real.log θ)
    (correction : -2*Real.log θ ≤ d*j-Real.log 32)
    (j1 : 1 ≤ j) (d0 : 0 < d) (cost32 : 4*Real.log 32 ≤ d*j)
    {b : ℝ} (bin : b ≤ (t+1)*j)
    (budget : P ≤ (2+parent.profile.deficit)^(2+ε/20))
    (fee : (B.rank:ℝ)-parent.frame.rank ≤ C*P*(2+parent.profile.deficit)^(ε/20)*cap)
    (width : B.logWidth ≤ parent.frame.logWidth+
      C * Real.log (2+parent.profile.rank*(2+parent.profile.deficit))^2)
    (rst : Restart (normalize (mask seed.A)) prior aux (normalize (mask B.window))
      (seed.frame.window.card:ℝ) j (d*j) b k) :
    GainOn parent B (2*C) γ ε
    ∨
    ((∀ y, (seed.frame.window.card:ℝ)*conv (conv (normalize (mask seed.A)) prior)
        (normalize (mask B.window)) y ≤ Real.exp (cap*(2+parent.profile.deficit)^(-(ε/20)))) ∧
      d*j/2 ≤ MixedMoment.energy (seed.frame.window.card:ℝ) (nextOrder t d k)
        (conv (conv (conv (normalize (mask seed.A)) prior) (normalize (mask B.window))) aux)) := by
  classical
  let f := conv (normalize (mask seed.A)) (normalize (mask B.window))
  let W : ℝ := seed.frame.window.card
  let L := 2+parent.profile.deficit
  have hW : 0 < W := by dsimp [W]; exact_mod_cast seed.frame.window_nonempty.card_pos
  have hL : 0 < L := by dsimp [L]; linarith [parent.profile.deficit_nonneg]
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image univ f Finset.univ_nonempty
  have maximal (y : ZMod n) : f y ≤ f x := hx y (mem_univ y)
  obtain ⟨z,hz⟩ := rst.peak
  have hh : Real.exp (d*j-Real.log 32) ≤ W*f x :=
    hz.trans (mul_le_mul_of_nonneg_left (maximal z) hW.le)
  have pos : 0 < W*f x := (Real.exp_pos _).trans_le hh
  let w := Real.log (W*f x)
  have low : d*j-Real.log 32 ≤ w := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hh
  by_cases accept : cap*L^(-(ε/20)) ≤ w
  · left
    let g := θ*(W*f x)
    have gp : 0 < g := mul_pos hθ pos
    have logg : Real.log g = Real.log θ+w := Real.log_mul hθ.ne' pos.ne'
    have lg : γ ≤ Real.log g := by rw [logg]; linarith
    have pay : PromotionSchedule.Payment L (ε/20) C ((B.rank:ℝ)-parent.frame.rank) (Real.log g) :=
      Or.inr ⟨P,cap,w,budget,cap0,fee,accept,by rw [logg]; linarith⟩
    refine ⟨Bohr.uniform ({0} : Finset (ZMod n)),x+shift,g,?_,?_,gp,lg,?_,
      PromotionSchedule.payment_rank hL hC (hγ.le.trans lg) pay,?_⟩
    · intro y
      simp [Bohr.uniform]
      split <;> norm_num
    · exact Bohr.uniform_mass _ (Finset.singleton_nonempty _)
    · rw [conv_zero]
      simpa only [← uniform_mask] using parent_peak parent seed B x shift retained embed
    · exact width.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (show C ≤ 2*C by linarith) (sq_nonneg _)))
  · right
    refine ⟨?_,next_strength _ _ _ _ rst j1 d0 bin cost32⟩
    intro y
    have upper : W*f x ≤ Real.exp (cap*L^(-(ε/20))) := by
      rw [← Real.exp_log pos]
      exact Real.exp_le_exp.mpr (le_of_not_ge accept)
    exact (RichDecision.reject_cap _ prior _ x hW.le hp mp maximal y).trans upper

end R3.RichPhysical
