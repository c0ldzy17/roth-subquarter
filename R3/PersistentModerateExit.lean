import R3.PromotedNodeExit
import R3.PromotedMarkMass

/-! The literal moderate tag of the persistent physical cold iteration
discharges the marked-event input to the arithmetic increment. -/
namespace R3.PromotedModerate
open PhysicalChart SparseFirstLevel ColdPhysicalState RealShiftLaw
open ModerateSeed (A γ)
open SampleGeometryCost (seedState)
open PhysicalColdRepeat (strength Moderate)

theorem persistent_exit (ε M C c a₀ : ℝ) (hε : 0<ε) (m1 : 1≤M) (c0 : 0≤C)
    (cp : 0<c) (a0 : 0<a₀) :
    ∃ α D : ℝ, 0<α ∧ 200≤D ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank → s.density<α →
      ∀ (E : Entry s) (past : Law (ZMod (2*N+1))) (node : Node (2*N+1)) (u : ℝ),
      Supported past (reserve E.seed.layout) → node.C.window⊆reserve E.seed.layout →
      node.C.rank=s.frame.rank →
      node.C.logWidth≤s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 →
      1+node.P≤(M*(2+s.profile.deficit)^(ε/20))*(1+128*(2+s.profile.deficit)^2) →
      u≤(ε/200)/(2*c)*Real.log (2+s.profile.deficit) →
      let ν:=(uniform (A E) (seedState E.seed).live).smooth past
      Real.log (17/16:ℝ)≤strength ν E.W c node →
      Moderate ν E.W c a₀ u node → ∃ V, FinePhysicalShell.Fine V ∧ GainOn s V D γ ε := by
  obtain ⟨D,hD,act⟩:=node_exit ε M C hε m1 c0
  let θ:=MomentStateLevels.fraction (1+c) a₀
  have θp : 0<θ := MomentStateLevels.fraction_pos (by linarith only [cp]) a0
  refine ⟨massThreshold θ (ε/200),D,mass_threshold_pos _ _,hD,?_⟩
  intro N s d1 sparse E past node u sp sub rank width price cut ν level moderate
  obtain ⟨H,hn,hi,mark⟩:=moderate
  have pos : 0≤strength ν E.W c node := (Real.log_nonneg (by norm_num : (1:ℝ)≤17/16)).trans level
  have kg:=mass_floor s (by positivity : 0<ε/200) θp cp pos cut sparse
  exact act d1 E past node sp sub rank width price H hn
    (fun x hx=>(Real.exp_le_exp.mpr (by linarith only [level])).trans (hi x hx)) (kg.trans mark)

end R3.PromotedModerate
