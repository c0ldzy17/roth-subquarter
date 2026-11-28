import R3.PersistentModerateExit
import R3.PhysicalColdCross

/-! Both moderate tags in the first physical epoch share one universal
parent fee and density threshold, using the epoch's actual cutoff. -/
namespace R3.PromotedModerate
open PhysicalChart ColdPhysicalState RealShiftLaw SparseFirstLevel
open ModerateSeed (A γ)
open SampleGeometryCost (seedState)

theorem cross_tag {n : ℕ} [NeZero n] (ν : Law (ZMod n)) (W a₀ u : ℝ) (node : Node n) :
    PhysicalColdCross.Moderate ν W a₀ u node ↔ PhysicalColdRepeat.Moderate ν W 1 a₀ u node := by
  norm_num [PhysicalColdCross.Moderate,PhysicalColdRepeat.Moderate,PhysicalColdRepeat.strength]

theorem both_tags {ε M C c a₀ δ : ℝ} (hε : 0<ε) (m1 : 1≤M) (c0 : 0≤C)
    (cp : 0<c) (c1 : c≤1) (ap : 0<a₀) (δ0 : 0≤δ) (δ1 : δ≤ε/20) :
    ∃ α D : ℝ, 0<α ∧ 200≤D ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank → s.density<α →
      ∀ (E : Entry s) (past : Law (ZMod (2*N+1))) (node : Node (2*N+1)),
      Supported past (reserve E.seed.layout) → node.C.window⊆reserve E.seed.layout →
      node.C.rank=s.frame.rank →
      node.C.logWidth≤s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 →
      1+node.P≤(M*(2+s.profile.deficit)^(ε/20))*(1+128*(2+s.profile.deficit)^2) →
      let ν:=(uniform (A E) (seedState E.seed).live).smooth past
      let u:=δ*Real.log (2+s.profile.deficit)/(20*(1+c))
      ((Real.log (17/16:ℝ)≤MixedMoment.energy E.W 2 (node.law ν).val ∧ PhysicalColdCross.Moderate ν E.W a₀ u node) ∨
        (Real.log (17/16:ℝ)≤PhysicalColdRepeat.strength ν E.W c node ∧ PhysicalColdRepeat.Moderate ν E.W c a₀ u node)) →
      ∃ V, FinePhysicalShell.Fine V ∧ GainOn s V D γ ε := by
  obtain ⟨α₁,D₁,p₁,d₁,h₁⟩:=persistent_exit ε M C 1 a₀ hε m1 c0 (by norm_num) ap
  obtain ⟨α₂,D₂,p₂,_,h₂⟩:=persistent_exit ε M C c a₀ hε m1 c0 cp ap
  refine ⟨min α₁ α₂,max D₁ D₂,lt_min p₁ p₂,d₁.trans (le_max_left ..),?_⟩
  intro N s d1 sparse E past node sp sub rk width price ν u tag
  have lg : 0≤Real.log (2+s.profile.deficit) := Real.log_nonneg (by linarith only [s.profile.deficit_nonneg])
  have b : 0≤δ*Real.log (2+s.profile.deficit) := mul_nonneg δ0 lg
  have div0 : 0<(20:ℝ)*(1+c) := by positivity
  have cbase : u≤(ε/200)/(2*1)*Real.log (2+s.profile.deficit) := by
    dsimp [u]
    rw [div_le_iff₀ div0]
    have jl:=mul_le_mul_of_nonneg_right δ1 lg
    have z:=mul_nonneg (mul_nonneg hε.le lg) cp.le
    nlinarith only [jl,z]
  have csmall : u≤(ε/200)/(2*c)*Real.log (2+s.profile.deficit) := by
    apply cbase.trans
    apply mul_le_mul_of_nonneg_right _ lg
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [c1])
  have gp : 0≤γ := Real.log_nonneg (by norm_num : (1:ℝ)≤1+1/16384)
  rcases tag with ⟨st,tag⟩|⟨st,tag⟩
  · obtain ⟨V,ff,paid⟩:=h₁ d1 (sparse.trans_le (min_le_left ..)) E past node u sp sub rk width price cbase
      (by norm_num only [PhysicalColdRepeat.strength, show (1:ℝ)+1=2 by norm_num]; exact st) ((cross_tag ν E.W a₀ u node).mp tag)
    exact ⟨V,ff,ModerateSeed.enlarge (le_max_left ..) gp paid⟩
  · obtain ⟨V,ff,paid⟩:=h₂ d1 (sparse.trans_le (min_le_right ..)) E past node u sp sub rk width price csmall st tag
    exact ⟨V,ff,ModerateSeed.enlarge (le_max_right ..) gp paid⟩

end R3.PromotedModerate
