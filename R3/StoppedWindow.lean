import R3.WeightedWindow
import R3.RealAdaptiveWalk

/-! Converting a terminal hit of a concrete adaptive posterior walk into
a translated hit of the original two distributions on a protected window. -/

open Finset
namespace R3.WeightedWindow
open RealShiftLaw LawFourier PhysicalChart
variable {n : ℕ} [NeZero n]

theorem law_ext {p q : Law (ZMod n)} (h : p.val=q.val) : p=q := by
  cases p; cases q; cases h; rfl

theorem signal_eq (p : Law (ZMod n)) (f : ZMod n→ℝ) (i : ZMod n) :
    RealShiftLaw.signal p f i = forward p f i := by
  unfold RealShiftLaw.signal forward
  rw [←Equiv.sum_comp (Equiv.addRight i) (fun y => p.val (y-i)*f y)]
  simp [add_comm]

theorem hit_forward (p q : Law (ZMod n)) (f : ZMod n→ℝ) :
    hit p q f = forward q (forward p f) 0 := by
  simp [hit_signal,signal_eq,forward]

theorem iterate_forward (q K : Law (ZMod n)) (k : ℕ) (f : ZMod n→ℝ) (x : ZMod n) :
    forward (iterateLaw q K k) f x = forward q (steps K k f) x := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    rw [iterateLaw,forward_smooth,funext (ih f),steps,forward_comm]

/-- Both sides of the stopped experiment have the same preceding convolution
history. Move both copies into a single nuisance shift before removing it. -/
theorem stopped_hit (u q past p₁ q₁ K : Law (ZMod n)) (k : ℕ) (f : ZMod n→ℝ)
    (hp : p₁.val=(u.smooth past).val) (hq : q₁.val=(q.smooth past).val) :
    hit p₁ (iterateLaw q₁ K k) f =
    forward (q.smooth (past.smooth past)) (steps K k (forward u f)) 0 := by
  rw [law_ext hp,law_ext hq,hit_forward,iterate_forward]
  simp only [funext (forward_smooth u past f),
    funext (steps_forward K past k (forward u f)),forward_smooth]
  rw [funext (forward_comm q past (steps K k (forward u f)))]

/-- All inputs are expressed as the actual stopping kernel and its physical
history; the result directly measures the original translated marked set. -/
theorem from_stopped (S : Frame n) (protection : DensePhysical.Protected S) (R : ℕ)
    (u q p₁ q₁ past K : Law (ZMod n)) (H : Finset (ZMod n)) (k : ℕ) {e h : ℝ}
    (hp : p₁.val=(u.smooth past).val) (hq : q₁.val=(q.smooth past).val)
    (he : 0<e) (he1 : e≤1) (hk : cutoff (alg u H) e ≤ k)
    (retained : h ≤ hit p₁ (iterateLaw q₁ K k) (EntropyLevel.marked H))
    (dimension : ∀ F ⊆ (detected K).image EntropyLevel.frequency,
      PhaseFrame.rieszBound S.window F → F.card ≤ R) :
    ∃ V : Frame n, DensePhysical.Protected V ∧ V.rank≤S.rank+R ∧ V.window⊆S.window ∧
      V.radius=min (S.radius/(PhaseFrame.divisor S.rank R (tolerance e):ℝ))
        (PhaseFrame.newRadius (tolerance e) R)/2 ∧
      ∃ a, h-e ≤ ∑ y∈H, (((u.smooth q).smooth (uniform V.window V.window_nonempty)).val (y-a)) := by
  exact from_selected S protection R u q (past.smooth past) K H k he he1 hk
    (retained.trans_eq (stopped_hit _ _ _ _ _ _ _ _ hp hq)) dimension

end R3.WeightedWindow
