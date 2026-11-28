import R3.EpochMark
import R3.UpperModerateExit
import R3.EpochModerateExit
import R3.PhysicalEpochHistory

/-! The three moderate tags use a single density threshold and fee. The
history form discharges both support obligations and inherited rank. -/

namespace R3.EpochMark
open PhysicalChart SparseFirstLevel ColdPhysicalState RealShiftLaw PromotedModerate
open ModerateSeed (A γ)
open SampleGeometryCost (seedState)

theorem moderate_gain {ε M C c δ : ℝ} (hε : 0<ε) (m1 : 1≤M) (c0 : 0≤C)
    (cp : 0<c) (c1 : c≤1) (d0 : 0≤δ) (d1 : δ≤ε/20) :
    ∃ α D : ℝ, 0<α ∧ 200≤D ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank → s.density<α →
      ∀ (E : Entry s) (past : Law (ZMod (2*N+1))) (node : Node (2*N+1)) (t : ℝ),
      Supported past (reserve E.seed.layout) → node.C.window⊆reserve E.seed.layout →
      node.C.rank=s.frame.rank →
      node.C.logWidth≤s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 →
      1+node.P≤(M*(2+s.profile.deficit)^(ε/20))*(1+128*(2+s.profile.deficit)^2) →
      let ν := (uniform (A E) (seedState E.seed).live).smooth past
      ModerateAt ν E.W t c (Real.log (17/16:ℝ)) δ (2+s.profile.deficit) node →
      ∃ V, FinePhysicalShell.Fine V ∧ GainOn s V D γ ε := by
  let a:=Real.log (17/16:ℝ)
  have ap : 0<a := Real.log_pos (by norm_num)
  obtain ⟨α₁,D₁,p₁,d₁,upper⟩:=upper_exit ε M C a δ hε m1 c0 ap d1
  obtain ⟨α₂,D₂,p₂,_,cold⟩:=both_tags (ε:=ε) (M:=M) (C:=C) (c:=c) (a₀:=a) (δ:=δ)
    hε m1 c0 cp c1 ap d0 d1
  refine ⟨min α₁ α₂,max D₁ D₂,lt_min p₁ p₂,d₁.trans (le_max_left ..),?_⟩
  intro N s rank sparse E past node t sp sub nr width price ν mark
  have gp : 0≤γ := Real.log_nonneg (by norm_num : (1:ℝ)≤1+1/16384)
  rcases mark with ⟨i,hi,gt,st,m⟩|m
  · let v:=PromotionSchedule.descend t i
    obtain ⟨V,f,g⟩:=upper rank (sparse.trans_le (min_le_left ..)) E past node v gt.le
      sp sub nr width price st m
    exact ⟨V,f,ModerateSeed.enlarge (le_max_left ..) gp g⟩
  · obtain ⟨V,f,g⟩:=cold rank (sparse.trans_le (min_le_right ..)) E past node sp sub nr width price m
    exact ⟨V,f,ModerateSeed.enlarge (le_max_right ..) gp g⟩

theorem moderate_gain_history {ε M C c δ : ℝ} (hε : 0<ε) (m1 : 1≤M) (c0 : 0≤C)
    (cp : 0<c) (c1 : c≤1) (d0 : 0≤δ) (d1 : δ≤ε/20) :
    ∃ α D : ℝ, 0<α ∧ 200≤D ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank → s.density<α →
      ∀ (E : Entry s) (past : Law (ZMod (2*N+1))) (start node : Node (2*N+1)) (t : ℝ)
        {H k m : ℕ}, PhysicalEpochHistory.History E.seed.layout H k m start node past → m≤H →
      node.C.logWidth≤s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 →
      1+node.P≤(M*(2+s.profile.deficit)^(ε/20))*(1+128*(2+s.profile.deficit)^2) →
      let ν := (uniform (A E) (seedState E.seed).live).smooth past
      ModerateAt ν E.W t c (Real.log (17/16:ℝ)) δ (2+s.profile.deficit) node →
      ∃ V, FinePhysicalShell.Fine V ∧ GainOn s V D γ ε := by
  obtain ⟨α,D,hα,hD,act⟩:=moderate_gain hε m1 c0 cp c1 d0 d1
  refine ⟨α,D,hα,hD,?_⟩
  intro N s rank sparse E past start node t H k m hist sm width price
  obtain ⟨sp,sub⟩:=PhysicalEpochHistory.inputs hist sm
  have nr:=PhysicalEpochHistory.trace_rank hist.cold
  rw [hist.first] at nr
  exact act rank sparse E past node t sp sub nr width price

end R3.EpochMark
