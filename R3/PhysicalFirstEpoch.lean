import R3.PhysicalColdCross
import R3.PhysicalColdResult
import R3.PhysicalEntryNode

/-! From an actual order-two seed through an actual protected crossing
and the complete small-order search. Every terminating level set is
measured under the physical source/auxiliary convolution. -/

open Filter Finset R3.PhysicalChart R3.RichExtraction R3.RealShiftLaw R3.ColdPhysicalState
open R3.MixedMoment R3.ColdEpoch R3.PhysicalColdRepeat R3.FinePhysicalShell
namespace R3.PhysicalFirstEpoch

theorem search {c δ a₀ : ℝ} (hc : 0<c) (hc' : c≤1/16) (hd : 0<δ) (ha : 0<a₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) [NeZero n] (ν : Law (ZMod n)) (start : Node n) (H : ℕ) (W K : ℝ),
    0<W → K≤L → L^2≤start.P → a₀≤energy W 2 (start.law ν).val → (∀ z,W*ν.val z≤Real.exp K) →
    let G := 1/(4*c)
    let ρ := Real.log (1+3*c)/Real.log G
    let u := δ*Real.log L/(20*(1+c))
    PhysicalColdCross.Moderate ν W a₀ u start ∨ PhysicalColdCross.Rich ν W K c u H start ∨
    ∃ y : Node n, Edge H start y ∧ y.P=(133+9/(c/16))*start.P ∧
      ∃ i<horizon G K a₀, ∃ s : Node n,
        s.C.rank=y.C.rank ∧ s.C.radius=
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
    obtain ⟨i,hi,z,path,st,pr,ex⟩ := PhysicalColdEpoch.find_exit ν y H hW hc hc' ha
      ((by linarith only [ug,ha] : a₀≤(u-1)/2).trans active) (by linarith only [ug,ha] : 2≤u) cap
      (feasible K y.P hK reserve)
    exact ⟨i,hi,z,(PhysicalColdResult.path_geometry path).1,
      (PhysicalColdResult.path_geometry path).2,st,pr,ex⟩

end R3.PhysicalFirstEpoch
