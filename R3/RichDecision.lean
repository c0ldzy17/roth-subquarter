import R3.RichRestart
import R3.PromotionSchedule
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! A measured rich window yields a progression-free restriction with paid
rank, or a pointwise upper bound on the actual rejected source convolution. -/
open Finset
open scoped BigOperators
namespace R3.RichDecision
open RichExtraction RichRestart
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The selected chart is written in the local coordinates of the kernel. -/
def chart (A V : Finset G) (x : G) : Finset G := V.filter (fun y => x-y ∈ A)

omit [Fintype G] in
theorem chart_subset (A V : Finset G) (x : G) : chart A V x ⊆ V :=
  Finset.filter_subset _ _

omit [Fintype G] in
theorem free_chart (A V : Finset G) (x : G) (hA : ThreeAPFree (A : Set G)) :
    ThreeAPFree (chart A V x : Set G) := by
  intro a ha b hb c hc he
  have h (z : G) (hz : z ∈ chart A V x) : x-z ∈ A := (Finset.mem_filter.mp hz).2
  have hm : (x-a)+(x-c) = (x-b)+(x-b) := by
    calc
      _ = (x+x)-(a+c) := by abel
      _ = (x+x)-(b+b) := by rw [he]
      _ = _ := by abel
  exact sub_right_inj.mp (hA (h a ha) (h b hb) (h c hc) hm)

theorem density_identity (A V : Finset G) (x : G) :
    conv (normalize (mask A)) (normalize (mask V)) x =
      (chart A V x).card / ((A.card : ℝ)*V.card) := by
  classical
  have raw : conv (mask V) (mask A) x = mass (mask (chart A V x)) := by
    unfold conv mass
    apply sum_congr rfl
    intro y _
    by_cases hv : y ∈ V <;> by_cases ha : x-y ∈ A <;> simp [chart, mask, hv, ha]
  rw [normalize_left_conv, conv_comm (mask A), normalize_left_conv, raw,
    mass_mask, mass_mask, mass_mask]
  ring

/-- The exact change of density is at least the measured peak times the
retained fraction relating the seed to the old base density. -/
theorem measured_gain (A V : Finset G) (x : G) {W α θ : ℝ}
    (hW : 0 < W) (hα : 0 < α) (hθ : 0 < θ)
    (hA : A.Nonempty) (hV : V.Nonempty) (seed : θ*α ≤ (A.card:ℝ)/W)
    (peakPos : 0 < W*conv (normalize (mask A)) (normalize (mask V)) x) :
    Real.log θ + Real.log (W*conv (normalize (mask A)) (normalize (mask V)) x) ≤
      Real.log (((chart A V x).card / (V.card:ℝ))/α) := by
  have a0 : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have v0 : 0 < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have mult : θ * (W*conv (normalize (mask A)) (normalize (mask V)) x) ≤
      ((chart A V x).card / (V.card:ℝ))/α := by
    rw [density_identity]
    have ss := (le_div_iff₀ hW).mp seed
    field_simp [a0.ne',v0.ne',hα.ne']
    nlinarith only [mul_le_mul_of_nonneg_right ss (Nat.cast_nonneg (chart A V x).card : (0:ℝ) ≤ _)]
  simpa only [Real.log_mul hθ.ne' peakPos.ne'] using Real.log_le_log (mul_pos hθ peakPos) mult

omit [DecidableEq G] in
/-- A rejected kernel bounds the real source at every point after smoothing,
including an arbitrary previous probability convolution. -/
theorem reject_cap (source prior K : G → ℝ) (x : G) {W : ℝ}
    (hW : 0 ≤ W) (hp : ∀ z, 0 ≤ prior z) (mp : mass prior = 1)
    (maximal : ∀ y, conv source K y ≤ conv source K x) (y : G) :
    W * conv (conv source prior) K y ≤ W*conv source K x := by
  have eq : conv (conv source prior) K = conv (conv source K) prior := by
    rw [conv_assoc,conv_comm prior K,←conv_assoc]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (cap_conv _ prior _ maximal hp mp y) hW

/-- A usable projection of an actual rich kernel. The accepted branch
exhibits the chart and pays the rank with its actual gain over the old
density. The rejection instead caps the posterior source at every point.
The hypotheses on P, cost, cap and retained seed density are explicit. -/
theorem paid_or_rejected (A V : Finset G) (hA : A.Nonempty) (hV : V.Nonempty)
    (free : ThreeAPFree (A : Set G)) (prior aux : G → ℝ)
    (hp : ∀ z, 0 ≤ prior z) (mp : mass prior = 1)
    {W α θ L δ C P cap cost j g b γ : ℝ} {k : ℕ}
    (hW : 0 < W) (hα : 0 < α) (hθ : 0 < θ) (hL : 0 < L)
    (hC : 0 ≤ C) (hγ : 0 < γ) (cap0 : 0 ≤ cap)
    (seed : θ*α ≤ (A.card:ℝ)/W)
    (floor : γ ≤ g-Real.log 32+Real.log θ)
    (correction : -2*Real.log θ ≤ g-Real.log 32)
    (budget : P ≤ L^(2+δ)) (fee : cost ≤ C*P*L^δ*cap)
    (rst : Restart (normalize (mask A)) prior aux (normalize (mask V)) W j g b k) :
    (∃ x : G, let T := chart A V x
      let gain := Real.log (((T.card:ℝ)/V.card)/α)
      T ⊆ V ∧ ThreeAPFree (T : Set G) ∧ γ ≤ gain ∧
        PromotionSchedule.Payment L δ C cost gain ∧ cost ≤ (2*C)*L^(2+3*δ)*gain)
    ∨
    (∀ y : G, W * conv (conv (normalize (mask A)) prior) (normalize (mask V)) y ≤
      Real.exp (cap*L^(-δ))) := by
  classical
  let f := conv (normalize (mask A)) (normalize (mask V))
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image univ f (Finset.univ_nonempty)
  have maximal (y : G) : f y ≤ f x := hx y (mem_univ _)
  obtain ⟨y,hy⟩ := rst.peak
  let w := Real.log (W*f x)
  have low : Real.exp (g-Real.log 32) ≤ W*f x :=
    hy.trans (mul_le_mul_of_nonneg_left (maximal y) hW.le)
  have xpos : 0 < W*f x := (Real.exp_pos _).trans_le low
  have wlow : g-Real.log 32 ≤ w := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) low
  by_cases threshold : cap*L^(-δ) ≤ w
  · left
    let gain := Real.log ((((chart A V x).card:ℝ)/V.card)/α)
    have loggain : Real.log θ+w ≤ gain := measured_gain A V x hW hα hθ hA hV seed xpos
    have hg : γ ≤ gain := by linarith
    have pay : PromotionSchedule.Payment L δ C cost gain :=
      Or.inr ⟨P,cap,w,budget,cap0,fee,threshold,by linarith⟩
    exact ⟨x,chart_subset A V x,free_chart A V x free,hg,pay,
      PromotionSchedule.payment_rank hL hC (hγ.le.trans hg) pay⟩
  · right
    intro y
    have upper : W*f x ≤ Real.exp (cap*L^(-δ)) := by
      rw [← Real.exp_log xpos]
      exact Real.exp_le_exp.mpr (le_of_not_ge threshold)
    exact (reject_cap _ prior _ x hW.le hp mp maximal y).trans upper

end R3.RichDecision
