import R3.PhysicalColdEpoch

/-! The complete small-order epoch at every sufficiently large local
density deficit.  The searched path keeps the old rank, pays an exact
width factor at each step, and ends at a genuine moderate or rich mark. -/

open Filter Finset R3.PhysicalChart R3.ColdPhysicalState R3.RealShiftLaw
open R3.ColdEpoch R3.PhysicalColdRepeat R3.PromotionSchedule R3.FinePhysicalShell
namespace R3.PhysicalColdResult
variable {n : ℕ} [NeZero n]

theorem path_geometry {H ℓ : ℕ} {a b : Node n} (tr : Trace (Edge H) ℓ a b) :
    b.C.rank = a.C.rank ∧ b.C.radius =
      a.C.radius/(narrowCost a.C.rank (CarrierClock.budget a.C.rank H):ℝ)^ℓ := by
  induction tr with
  | nil _ => simp
  | snoc _ edge ih =>
    refine ⟨edge.1.trans ih.1,?_⟩
    rw [edge.2.1,ih.2,ih.1,pow_succ,div_div]

theorem finish {c δ a₀ : ℝ} (hc : 0<c) (hc' : c≤1/16) (hd : 0<δ) (ha : 0<a₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (ν : Law (ZMod n)) (start : Node n) (H : ℕ) (W K : ℝ),
      0<W → K≤L → L^2≤ start.P → a₀≤strength ν W c start →
      (∀ z,W*ν.val z≤Real.exp K) →
      let G := 1/(4*c)
      let ρ := Real.log (1+3*c)/Real.log G
      let u := δ*Real.log L/(20*(1+c))
      ∃ i<horizon G K a₀, ∃ s : Node n,
        s.C.rank=start.C.rank ∧ s.C.radius=
          start.C.radius/(narrowCost start.C.rank (CarrierClock.budget start.C.rank H):ℝ)^i ∧
        a₀≤strength ν W c s ∧ s.P≤(K/a₀)^ρ*start.P ∧
        (Moderate ν W c a₀ u s ∨ Rich ν W K c u H s) := by
  have coarse := Real.tendsto_log_atTop.eventually_ge_atTop (2*(20*(1+c))/δ)
  filter_upwards [coarse,eventually_feasible hc hd a₀] with L hl f
  intro ν start H W K hW hK hP h0 cap
  have hu : 2≤δ*Real.log L/(20*(1+c)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have g := (div_le_iff₀ hd).mp hl
    linarith only [g]
  obtain ⟨i,hi,s,path,st,pr,ex⟩ := PhysicalColdEpoch.find_exit ν start H hW hc hc' ha h0 hu cap
    (f K start.P hK hP)
  exact ⟨i,hi,s,(path_geometry path).1,(path_geometry path).2,st,pr,ex⟩

end R3.PhysicalColdResult
