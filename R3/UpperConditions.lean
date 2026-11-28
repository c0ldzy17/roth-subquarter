import R3.PhysicalUpperDescent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Thresholds on large orders and density deficit. They have no dependence on the cyclic modulus. -/
open Filter
namespace R3.PhysicalUpperDescent

noncomputable def cutoff (t δ L : ℝ) := δ*Real.log L/(20*t)
def Conditions (t δ a₀ L : ℝ) : Prop :=
  1≤L ∧ 2≤cutoff t δ L ∧ 4*(order t-1)*a₀ ≤ cutoff t δ L-1 ∧
  ∀ j : ℕ, cutoff t δ L-1<(j:ℝ) →
    t+2*Real.log (1+(j:ℝ))-Real.log (MomentStateLevels.fraction t a₀/2)≤(1/16)*(j:ℝ) ∧
      -(order t)*Real.log (3/4:ℝ)≤(j:ℝ)/16

theorem eventually_conditions {t δ a₀ : ℝ} (ht : 2≤t) (hδ : 0<δ) :
    ∀ᶠ L : ℝ in atTop, Conditions t δ a₀ L := by
  let F := MomentStateLevels.fraction t a₀
  have htp : 0<t := by linarith
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ColdOrderChange.eventually_bin_error t F (by norm_num : 0<(1/16:ℝ)))
  let E := max J (16*(-(order t)*Real.log (3/4:ℝ)))
  let M := max 2 (1+4*(order t-1)*a₀)
  have goal := Real.tendsto_log_atTop.eventually_ge_atTop (M*(20*t)/δ)
  filter_upwards [eventually_ge_atTop (1:ℝ),goal,ColdOrderChange.high_bins_eventually t δ E htp hδ]
    with L hL hlog hlarge
  have hu : M≤cutoff t δ L := by
    unfold cutoff
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [(div_le_iff₀ hδ).mp hlog]
  refine ⟨hL,(le_max_left ..).trans hu,by linarith only [(le_max_right 2 (1+4*(order t-1)*a₀)).trans hu],?_⟩
  intro j hj
  have h := hlarge j hj
  exact ⟨hJ _ ((le_max_left ..).trans h),by linarith only [(le_max_right J _).trans h]⟩

theorem stepCost_one {t : ℝ} (ht : 2≤t) : 1≤stepCost t := by
  have hq : 2≤order t := le_max_left ..
  have hx : 0<slopeFee t := by unfold slopeFee; positivity
  have tp : 0≤t+1 := by linarith only [ht]
  have q : 0≤3*(t+1)/slopeFee t := by positivity
  unfold stepCost
  linarith only [ht,q]

end R3.PhysicalUpperDescent
