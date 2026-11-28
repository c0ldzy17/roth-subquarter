import R3.PhysicalColdRepeat

/-! The bounded-price stopping argument at small order on the actual
physical windows and auxiliary laws returned by each call. -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.RichExtraction R3.RealShiftLaw R3.ColdPhysicalState
open R3.PhysicalColdRepeat R3.PromotionSchedule R3.ColdEpoch
namespace R3.PhysicalColdEpoch
variable {n : ℕ} [NeZero n]

private theorem feasible_mono {c a₀ u K P P' : ℝ} (hc : 0≤c) (pp : P≤P')
    (h : Feasible c a₀ u K P) : Feasible c a₀ u K P' := by
  intro j ju jk
  obtain ⟨a,b,d,e⟩ := h j ju jk
  exact ⟨a,b,by linarith,by linarith only [e,mul_le_mul_of_nonneg_left pp hc]⟩

theorem find_exit (ν : Law (ZMod n)) (start : Node n) (H : ℕ)
    {W K c a₀ u : ℝ} (hW : 0<W) (hc : 0<c) (hc' : c≤1/16)
    (h0 : 0<a₀) (initial : a₀≤strength ν W c start) (hu : 2≤u)
    (cap : ∀z,W*ν.val z≤Real.exp K) (budget : Feasible c a₀ u K start.P) :
    let G := 1/(4*c)
    let ρ := Real.log (1+3*c)/Real.log G
    ∃ i < horizon G K a₀, ∃ s : Node n, Trace (Edge H) i start s ∧
      a₀≤strength ν W c s ∧ s.P≤(K/a₀)^ρ*start.P ∧
      (Moderate ν W c a₀ u s ∨ Rich ν W K c u H s) := by
  let G := 1/(4*c)
  let B := 1+3*c
  let ρ := Real.log B/Real.log G
  have gr : 1<G := (one_lt_div (by positivity)).mpr (by linarith)
  have gp : 0<G := by linarith
  have br : 1<B := by dsimp [B]; linarith
  have bp : 0<B := by linarith
  have hp : 0≤ρ := (div_pos (Real.log_pos br) (Real.log_pos gr)).le
  have compare : B≤G^ρ := by
    rw [Real.rpow_def_of_pos gp]
    have eq : Real.log G*ρ=Real.log B := by dsimp [ρ]; field_simp [(Real.log_pos gr).ne']
    rw [eq,Real.exp_log bp]
  have limited (s : Node n) : strength ν W c s≤K :=
    MomentStateLevels.energy_cap (s.law ν) hW (by linarith) (s.law_cap hW cap)
  have kpos := (h0.trans_le initial).trans_le (limited start)
  let legal := fun (_:ℕ) (s:Node n)=>start.P≤s.P ∧ a₀≤strength ν W c s
  let exits := fun (_:ℕ) (s:Node n)=>Moderate ν W c a₀ u s ∨ Rich ν W K c u H s
  have nxt (i : ℕ) (_ : i<horizon G K a₀) (s : Node n) (_ : Trace (Edge H) i start s)
      (v : legal i s) (_ : s.P≤(K/a₀)^ρ*start.P) :
      exits i s ∨ ∃ y, Edge H s y ∧ legal (i+1) y ∧
        G*strength ν W c s≤strength ν W c y ∧ y.P≤B*s.P := by
    rcases PhysicalColdRepeat.call ν s H hW hc hc' h0 v.2 hu cap
      (feasible_mono hc.le v.1 budget) with md|rc|⟨y,ed,price,gain⟩
    · exact Or.inl (Or.inl md)
    · exact Or.inl (Or.inr rc)
    · have py : s.P≤y.P := by rw [price]; nlinarith only [mul_nonneg hc.le s.pos]
      have gy : strength ν W c s≤G*strength ν W c s :=
        (le_mul_of_one_le_left (h0.trans_le v.2).le gr.le)
      exact Or.inr ⟨y,ed,⟨v.1.trans py,v.2.trans (gy.trans gain)⟩,gain,price.le⟩
  obtain ⟨i,hi,s,path,v,price,exit⟩ := ColdEpoch.search start (Edge H) legal exits
    (strength ν W c) Node.P gr bp.le hp compare h0 start.pos initial
    (horizon G K a₀) (horizon_spent gr kpos h0) ⟨le_rfl,initial⟩
    (fun _ _ s _ _=>limited s) nxt
  exact ⟨i,hi,s,path,v.2,price,exit⟩

end R3.PhysicalColdEpoch
