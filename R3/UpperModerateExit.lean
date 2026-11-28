import R3.PhysicalUpperDescent
import R3.PromotedNodeExit
import R3.PromotedMarkMass

/-! The literal moderate tag of the persistent physical cold iteration
discharges the marked-event input to the arithmetic increment. -/
namespace R3.PromotedModerate
open PhysicalChart SparseFirstLevel ColdPhysicalState RealShiftLaw
open ModerateSeed (A γ)
open SampleGeometryCost (seedState)
open PhysicalColdRepeat (strength Moderate)

theorem upper_exit (ε M C a₀ δ : ℝ) (hε : 0<ε) (m1 : 1≤M) (c0 : 0≤C)
    (a0 : 0<a₀) (δ1 : δ≤ε/20) :
    ∃ α D : ℝ, 0<α ∧ 200≤D ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank → s.density<α →
      ∀ (E : Entry s) (past : Law (ZMod (2*N+1))) (node : Node (2*N+1)) (t : ℝ), 2≤t →
      Supported past (reserve E.seed.layout) → node.C.window⊆reserve E.seed.layout →
      node.C.rank=s.frame.rank →
      node.C.logWidth≤s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 →
      1+node.P≤(M*(2+s.profile.deficit)^(ε/20))*(1+128*(2+s.profile.deficit)^2) →
      let u:=δ*Real.log (2+s.profile.deficit)/(20*t)
      let ν:=(uniform (A E) (seedState E.seed).live).smooth past
      Real.log (17/16:ℝ)≤MixedMoment.energy E.W t (node.law ν).val →
      PhysicalUpperDescent.Moderate ν E.W t a₀ u node → ∃ V, FinePhysicalShell.Fine V ∧ GainOn s V D γ ε := by
  obtain ⟨D,hD,act⟩:=node_exit ε M C hε m1 c0
  let θ:=MomentStateLevels.fraction 2 a₀
  have θp : 0<θ := MomentStateLevels.fraction_pos (by norm_num) a0
  refine ⟨massThreshold θ (ε/200),D,mass_threshold_pos _ _,hD,?_⟩
  intro N s d1 sparse E past node t t2 sp sub rank width price u ν level moderate
  obtain ⟨H,hn,hi,mark⟩:=moderate
  let a:=MixedMoment.energy E.W t (node.law ν).val
  have pos : 0≤a := (Real.log_nonneg (by norm_num : (1:ℝ)≤17/16)).trans level
  have lg : 0≤Real.log (2+s.profile.deficit) := Real.log_nonneg (by linarith only [s.profile.deficit_nonneg])
  have tp : 0<t-1 := by linarith only [t2]
  have cut : u≤(ε/200)/(2*(t-1))*Real.log (2+s.profile.deficit) := by
    dsimp [u]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have z:=mul_le_mul_of_nonneg_right δ1 (mul_nonneg lg (mul_nonneg (by norm_num : (0:ℝ)≤2) tp.le))
    nlinarith only [z,mul_nonneg hε.le lg]
  have kg:=mass_floor s (by positivity : 0<ε/200) θp tp pos cut sparse
  have compare : θ≤MomentStateLevels.fraction t a₀ := by
    unfold θ MomentStateLevels.fraction
    have b:=Real.exp_le_exp.mpr (show -((t-1)*a₀/2)≤-((2-1)*a₀/2) by
      nlinarith only [mul_le_mul_of_nonneg_right t2 a0.le])
    linarith only [b]
  have mass := (mul_le_mul_of_nonneg_right compare (Real.exp_pos ((t-1)*(a-u))).le).trans mark
  exact act d1 E past node sp sub rank width price H hn
    (fun x hx=>(Real.exp_le_exp.mpr (by linarith only [level])).trans (hi x hx)) (kg.trans mass)

end R3.PromotedModerate
