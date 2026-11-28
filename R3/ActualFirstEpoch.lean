import R3.PhysicalFirstEpoch

/-! The entire first fixed-source epoch starts on the genuine sparse
companion and ends on a physically marked moderate or rich alternative,
with one density threshold uniform in the modulus. -/
open Filter Finset R3.PhysicalChart R3.RichExtraction R3.RealShiftLaw R3.ColdPhysicalState
open R3.MixedMoment R3.ColdEpoch R3.PhysicalColdRepeat R3.FinePhysicalShell
open R3.SparseFirstLevel R3.PhysicalEntryNode
namespace R3.ActualFirstEpoch

theorem initial_cap {N : ℕ} {s : State (2*N+1)} (e : Entry s) :
    e.K≤2+s.profile.deficit := by
  change Real.log (2/s.density)≤2+Real.log s.density⁻¹
  rw [Real.log_div (by norm_num) s.density_pos.ne',Real.log_inv]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

def Outcome {N : ℕ} {s : State (2*N+1)} (e : Entry s) (c δ a₀ : ℝ) (H : ℕ) : Prop :=
    let ν := source e
    let start := state e
    let W := e.W
    let K := e.K
    let L := 2+s.profile.deficit
    let G := 1/(4*c)
    let ρ := Real.log (1+3*c)/Real.log G
    let u := δ*Real.log L/(20*(1+c))
    PhysicalColdCross.Moderate ν W a₀ u start ∨ PhysicalColdCross.Rich ν W K c u H start ∨
    ∃ y : Node (2*N+1), Edge H start y ∧ y.P=(133+9/(c/16))*start.P ∧
      ∃ i<horizon G K a₀, ∃ s : Node (2*N+1),
        s.C.rank=y.C.rank ∧ s.C.radius=
          y.C.radius/(narrowCost y.C.rank (CarrierClock.budget y.C.rank H):ℝ)^i ∧
        a₀≤strength ν W c s ∧ s.P≤(K/a₀)^ρ*y.P ∧
        (Moderate ν W c a₀ u s ∨ Rich ν W K c u H s)

theorem from_entry {c δ : ℝ} (hc : 0<c) (hc' : c≤1/16) (hd : 0<δ) :
    ∃ L₀ : ℝ, ∀ {N : ℕ} (s : State (2*N+1)) (e : Entry s) (H : ℕ),
      L₀≤2+s.profile.deficit → Outcome e c δ (Real.log (17/16:ℝ)) H := by
  have ha : 0<Real.log (17/16:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨L₀,h⟩ := eventually_atTop.mp (PhysicalFirstEpoch.search hc hc' hd ha)
  refine ⟨L₀,?_⟩
  intro N s e H large
  exact h (2+s.profile.deficit) large (2*N+1) (source e) (state e) H e.W e.K
    e.W_pos (initial_cap e) (reserve e) (strength2 e) (entry_cap e)

theorem initial {c δ C γ ε : ℝ} (hc : 0<c) (hc' : c≤1/16) (hd : 0<δ)
    (hC : 200≤C) (hγ : γ≤Real.log (1+1/16384:ℝ)) :
    ∃ L₀ : ℝ, ∀ {N : ℕ} (s : State (2*N+1)) (H : ℕ),
      Fine s.frame → L₀≤2+s.profile.deficit →
      Many s 50 ∨ (∃ V,Fine V ∧ GainOn s V C γ ε) ∨
        ∃ e : Entry s, Outcome e c δ (Real.log (17/16:ℝ)) H := by
  obtain ⟨L₀,h⟩ := from_entry hc hc' hd
  refine ⟨L₀,?_⟩
  intro N s H f large
  rcases initial_entry s f hC hγ with stop|gain|entry
  · exact Or.inl stop
  · exact Or.inr (Or.inl gain)
  · obtain ⟨e⟩:=entry
    exact Or.inr (Or.inr ⟨e,h s e H large⟩)

end R3.ActualFirstEpoch
