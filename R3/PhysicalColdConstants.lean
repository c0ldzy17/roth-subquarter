import R3.MomentStateLevels
import R3.TangentBudget

/-! Fixed small-order parameters satisfy every numerical high-bin test for
all sufficiently large density deficits and every carried quadratic reserve. -/

open Filter
namespace R3.PhysicalColdRepeat

def Feasible (c a₀ u K P : ℝ) : Prop :=
  ∀ j : ℕ,u-1<(j:ℝ) → (j:ℝ)≤K →
    (1+c)+2*Real.log (1+(j:ℝ))-Real.log (MomentStateLevels.fraction (1+c) a₀/2) ≤ (c/16)*j ∧
    -(1+c)*Real.log (3/4:ℝ)≤c*j/16 ∧ 2*Real.log 2+j≤P/4 ∧ 3*(j:ℝ)+Real.log 128≤c*P/4

theorem eventually_feasible {c δ : ℝ} (hc : 0<c) (hd : 0<δ) (a₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ K P : ℝ, K≤L → L^2≤P →
      Feasible c a₀ (δ*Real.log L/(20*(1+c))) K P := by
  let t := 1+c
  let θ := MomentStateLevels.fraction t a₀
  have ht : 0<t := by dsimp [t]; linarith
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ColdOrderChange.eventually_bin_error t θ
    (by positivity : (0:ℝ)<c/16))
  let T := max J (16*(-t*Real.log (3/4:ℝ))/c)
  filter_upwards [ColdOrderChange.high_bins_eventually t δ T ht hd,
    TangentBudget.eventually_overhead hc (by norm_num : (0:ℝ)≤3)] with L cutoff overhead
  intro K P hK hP j low up
  have jbig := cutoff j low
  have bj := (le_max_left J _).trans jbig
  have cst := (div_le_iff₀ hc).mp ((le_max_right J _).trans jbig)
  obtain ⟨size,room⟩ := overhead P j (3*(j:ℝ)) hP (up.trans hK) le_rfl
  exact ⟨hJ _ bj,by change -t*Real.log (3/4:ℝ)≤c*j/16; linarith only [cst],size,room⟩

end R3.PhysicalColdRepeat
