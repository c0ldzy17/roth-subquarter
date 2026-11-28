import R3.RichPhysical

/-! Full rich branch from a real-order test and its local priced sampler to
the exact paid-frame-or-restart alternatives for a reachable cyclic chart. -/
open Finset
open scoped BigOperators
namespace R3.RichPhysical
open RichExtraction RichRestart RichOrders PhysicalChart
variable {n : ℕ} [NeZero n]

/-- What the local sampler has to pay on the *returned* frame. It separately
retains the concrete rank fee and the logarithmic rank and radius losses. -/
def pricedFrame (parent : State n) (C P cap ε : ℝ) (K : ZMod n → ℝ) : Prop :=
  ∃ (B : Frame n) (u v : ℝ), K = normalize (mask B.window) ∧
    (B.rank:ℝ)-parent.frame.rank ≤ C*P*(2+parent.profile.deficit)^(ε/20)*cap ∧
    (2+(B.rank:ℝ))/(2+(parent.frame.rank:ℝ)) ≤ Real.exp u ∧
    parent.frame.radius/B.radius ≤ Real.exp v ∧
    u+v ≤ C*Real.log (2+parent.profile.rank*(2+parent.profile.deficit))^2

/-- A concrete rich bin and a priced sampler exhaust the rich branch. On
acceptance the result is the actual GainOn input for the original parent,
with the very sampled frame. On rejection the real previous auxiliary
remains: the smoothed original seed has small cap and a new uniform-order
lower bound. -/
theorem rich_step (parent seed : State n) (prior aux richAux : ZMod n → ℝ)
    (T N : Finset (ZMod n)) (shift : ZMod n)
    {θ C P cap j t d γ ε q U : ℝ}
    (hT : T.Nonempty) (hN : N.Nonempty) (hq : 1 < q) (hU : 0 < U)
    (hp : ∀ z, 0 ≤ prior z) (ha : ∀ z, 0 ≤ aux z) (hr : ∀ z, 0 ≤ richAux z)
    (mp : mass prior=1) (ma : mass aux=1) (mr : mass richAux=1)
    (embed : ∀ y ∈ seed.A, y+shift ∈ parent.A)
    (hθ : 0 < θ) (hC : 0 ≤ C) (hγ : 0 < γ) (cap0 : 0 ≤ cap)
    (retained : θ * parent.density ≤ seed.density)
    (j1 : 1 ≤ j) (d0 : 0 < d) (large : 4*(Real.log 32 + |Real.log θ| + γ) ≤ d*j)
    (bin : ∀ z ∈ T, Real.exp j ≤ (seed.frame.window.card:ℝ)*
      conv (conv (normalize (mask seed.A)) prior) aux z)
    (defbin : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ (t+1)*j)
    (rich : Real.log ((seed.frame.window.card:ℝ)/T.card)-j+d*j ≤
      MixedMoment.energy (seed.frame.window.card:ℝ) q (conv (normalize (mask T)) richAux))
    (budget : P ≤ (2+parent.profile.deficit)^(2+ε/20))
    (sampler : LensSampler (degree q) T N richAux (partition (degree q) T richAux) U
      (level (degree q) T richAux (seed.frame.window.card:ℝ)) (pricedFrame parent C P cap ε)) :
    ∃ B : Frame n, GainOn parent B (2*C) γ ε ∨
      ((∀ y, (seed.frame.window.card:ℝ)*conv (conv (normalize (mask seed.A)) prior)
          (normalize (mask B.window)) y ≤ Real.exp (cap*(2+parent.profile.deficit)^(-(ε/20)))) ∧
        d*j/2 ≤ MixedMoment.energy (seed.frame.window.card:ℝ) (nextOrder t d (degree q))
          (conv (conv (conv (normalize (mask seed.A)) prior) (normalize (mask B.window))) aux)) := by
  have w0 : 0 < (seed.frame.window.card:ℝ) := by exact_mod_cast seed.frame.window_nonempty.card_pos
  obtain ⟨K,⟨B,u,v,hK,fee,rank,rad,loss⟩,_,_,_,restart⟩ :=
    restart_of_real_bin (normalize (mask seed.A)) prior aux richAux T N hq w0 hT hN
      hU (norm_nonneg (mask_nonneg seed.A)) hp ha hr mp ma mr bin rich
      (pricedFrame parent C P cap ε) sampler
  subst K
  have width : B.logWidth ≤ parent.frame.logWidth+
      C*Real.log (2+parent.profile.rank*(2+parent.profile.deficit))^2 := by
    linarith [width_from_ratios parent.frame B rank rad]
  have p32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have aθ := abs_nonneg (Real.log θ)
  have nθ := neg_le_abs (Real.log θ)
  exact ⟨B,measured_or_restart parent seed B prior aux shift embed hp mp hθ hC hγ cap0 retained
    (by linarith) (by linarith) j1 d0 (by linarith) defbin budget fee width restart⟩

end R3.RichPhysical
