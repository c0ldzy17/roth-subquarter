import R3.ActualFirstEpoch

/-! The bounded-price stopping argument at small order on the actual
physical windows and auxiliary laws returned by each call. -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.RichExtraction R3.RealShiftLaw R3.ColdPhysicalState
open R3.PhysicalColdRepeat R3.PromotionSchedule R3.ColdEpoch
namespace R3.TraceFirstEpoch
variable {n : ℕ} [NeZero n]

private theorem feasible_mono {c a₀ u K P P' : ℝ} (hc : 0≤c) (pp : P≤P')
    (h : Feasible c a₀ u K P) : Feasible c a₀ u K P' := by
  intro j ju jk
  obtain ⟨a,b,d,e⟩ := h j ju jk
  exact ⟨a,b,by linarith,by linarith only [e,mul_le_mul_of_nonneg_left pp hc]⟩

theorem small_exit (ν : Law (ZMod n)) (start : Node n) (H : ℕ)
    {W K c a₀ u : ℝ} (hW : 0<W) (hc : 0<c) (hc' : c≤1/16)
    (h0 : 0<a₀) (initial : a₀≤strength ν W c start) (hu : 2≤u)
    (cap : ∀z,W*ν.val z≤Real.exp K) (budget : Feasible c a₀ u K start.P) :
    let G := 1/(4*c)
    let ρ := Real.log (1+3*c)/Real.log G
    ∃ i < horizon G K a₀, ∃ s : Node n, Trace (Edge H) i start s ∧
      start.P≤s.P ∧ a₀≤strength ν W c s ∧ s.P≤(K/a₀)^ρ*start.P ∧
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
  exact ⟨i,hi,s,path,v.1,v.2,price,exit⟩



open Filter R3.MixedMoment R3.FinePhysicalShell R3.SparseFirstLevel R3.PhysicalEntryNode
theorem search {c δ a₀ : ℝ} (hc : 0<c) (hc' : c≤1/16) (hd : 0<δ) (ha : 0<a₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) [NeZero n] (ν : Law (ZMod n)) (start : Node n) (H : ℕ) (W K : ℝ),
    0<W → K≤L → L^2≤start.P → a₀≤energy W 2 (start.law ν).val → (∀ z,W*ν.val z≤Real.exp K) →
    let G := 1/(4*c)
    let ρ := Real.log (1+3*c)/Real.log G
    let u := δ*Real.log L/(20*(1+c))
    PhysicalColdCross.Moderate ν W a₀ u start ∨ PhysicalColdCross.Rich ν W K c u H start ∨
    ∃ y : Node n, Edge H start y ∧ y.P=(133+9/(c/16))*start.P ∧
      ∃ i<horizon G K a₀, ∃ s : Node n,
        Trace (Edge H) i y s ∧ L^2≤s.P ∧ s.C.rank=y.C.rank ∧ s.C.radius=
          y.C.radius/(narrowCost y.C.rank (CarrierClock.budget y.C.rank H):ℝ)^i ∧
        a₀≤strength ν W c s ∧ s.P≤(K/a₀)^ρ*y.P ∧
        (Moderate ν W c a₀ u s ∨ Rich ν W K c u H s) := by
  let t := 1+c
  let θ := MomentStateLevels.fraction 2 a₀
  have ht : 0<t := by dsimp [t]; linarith
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ColdOrderChange.eventually_bin_error 2 θ (by positivity : 0<c/16))
  let E := max J (16*(-t*Real.log (3/4:ℝ))/c)
  have large := ColdOrderChange.high_bins_eventually t δ E ht hd
  have lim := Real.tendsto_log_atTop.eventually_ge_atTop ((3+2*a₀)*(20*t)/δ)
  filter_upwards [eventually_ge_atTop (1:ℝ),large,lim,eventually_feasible hc hd a₀]
    with L l1 cut grow feasible
  intro n inst ν start H W K hW hK hP strong cap
  let u := δ*Real.log L/(20*t)
  have ug : 3+2*a₀≤u := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [(div_le_iff₀ hd).mp grow]
  have lP : L≤start.P := le_trans (by nlinarith only [l1,sq_nonneg (L-1)] :
    L≤L^2) hP
  have num (j : ℕ) (ju : u-1<(j:ℝ)) (_ : (j:ℝ)≤K) :
      2+2*Real.log (1+(j:ℝ))-Real.log (θ/2)≤c*j/16 ∧
      -(1+c)*Real.log (3/4:ℝ)≤c*j/16 := by
    have hj := cut j ju
    have err := hJ _ ((le_max_left J _).trans hj)
    have e := (div_le_iff₀ hc).mp ((le_max_right J _).trans hj)
    exact ⟨by linarith only [err],by change -t*Real.log (3/4:ℝ)≤c*j/16; linarith only [e]⟩
  rcases PhysicalColdCross.prepare ν start H hW hc (by linarith) ha strong
    (by linarith only [ug,ha] : 2≤u) cap (l1.trans lP) (hK.trans lP) num with md|rich|⟨y,edge,price,active⟩
  · exact Or.inl md
  · exact Or.inr (Or.inl rich)
  · right; right
    refine ⟨y,edge,price,?_⟩
    have reserve : L^2≤y.P := by
      apply hP.trans
      rw [price]
      apply le_mul_of_one_le_left start.pos
      have : 0<9/(c/16) := by positivity
      linarith
    obtain ⟨i,hi,z,path,lower,st,pr,ex⟩ := small_exit ν y H hW hc hc' ha
      ((by linarith only [ug,ha] : a₀≤(u-1)/2).trans active) (by linarith only [ug,ha] : 2≤u) cap
      (feasible K y.P hK reserve)
    exact ⟨i,hi,z,path,reserve.trans lower,(PhysicalColdResult.path_geometry path).1,
      (PhysicalColdResult.path_geometry path).2,st,pr,ex⟩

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
        Trace (Edge H) i y s ∧ L^2≤s.P ∧ s.C.rank=y.C.rank ∧ s.C.radius=
          y.C.radius/(narrowCost y.C.rank (CarrierClock.budget y.C.rank H):ℝ)^i ∧
        a₀≤strength ν W c s ∧ s.P≤(K/a₀)^ρ*y.P ∧
        (Moderate ν W c a₀ u s ∨ Rich ν W K c u H s)

theorem from_entry {c δ : ℝ} (hc : 0<c) (hc' : c≤1/16) (hd : 0<δ) :
    ∃ L₀ : ℝ, ∀ {N : ℕ} (s : State (2*N+1)) (e : Entry s) (H : ℕ),
      L₀≤2+s.profile.deficit → Outcome e c δ (Real.log (17/16:ℝ)) H := by
  have ha : 0<Real.log (17/16:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨L₀,h⟩ := eventually_atTop.mp (search hc hc' hd ha)
  refine ⟨L₀,?_⟩
  intro N s e H large
  exact h (2+s.profile.deficit) large (2*N+1) (source e) (state e) H e.W e.K
    e.W_pos (ActualFirstEpoch.initial_cap e) (reserve e) (strength2 e) (entry_cap e)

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


end R3.TraceFirstEpoch
