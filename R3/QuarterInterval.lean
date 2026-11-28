import R3.PositiveSeedIteration
import R3.ModerateSeed
import R3.IntervalBounds

/-! The final implication from a gain for every actual sparse companion
to every fixed exponent below one quarter on integer intervals. -/

open Filter R3.PhysicalChart R3.FinePhysicalShell R3.SparseFirstLevel
namespace R3.QuarterInterval

def Local (ε : ℝ) : Prop :=
  ∃ α C : ℝ, 0<α ∧ 200≤C ∧
    ∀ {N : ℕ} (s : State (2*N+1)), 0<s.frame.rank → s.density<α →
      ∀ _e : Entry s, ∃ V, Fine V ∧ GainOn s V C ModerateSeed.γ ε

theorem shrink_density {α : ℝ} (hα : 0<α) (L₀ : ℝ) :
    ∃ β : ℝ, 0<β ∧ β≤α ∧ ∀ {n : ℕ} [NeZero n] (s : State n),
      s.density<β → L₀≤2+s.profile.deficit := by
  refine ⟨min α (Real.exp (2-L₀)),lt_min hα (Real.exp_pos _),min_le_left ..,?_⟩
  intro n inst s small
  have up := Real.log_lt_log s.density_pos (small.trans_le (min_le_right ..))
  rw [Real.log_exp] at up
  change L₀≤2+Real.log s.density⁻¹
  rw [Real.log_inv]
  linarith

theorem from_large {ε α C L₀ : ℝ} (hα : 0<α) (hC : 200≤C)
    (gain : ∀ {N : ℕ} (s : State (2*N+1)), 0<s.frame.rank → s.density<α →
      L₀≤2+s.profile.deficit → ∀ _e : Entry s, ∃ V,Fine V ∧ GainOn s V C ModerateSeed.γ ε) :
    Local ε := by
  obtain ⟨β,hβ,le,large⟩ := shrink_density hα L₀
  exact ⟨β,C,hβ,hC,fun s rank sparse e=>gain s rank (sparse.trans_le le) (large s sparse) e⟩

private theorem weaken {n : ℕ} [NeZero n] {s : State n} {V : Frame n} {C e ε : ℝ}
    (hC : 0≤C) (h : e≤ε) (g : GainOn s V C ModerateSeed.γ e) :
    GainOn s V C ModerateSeed.γ ε := by
  obtain ⟨p,z,r,norm,mass,pos,height,hit,rank,width⟩ := g
  have gr : 0≤Real.log r := (Real.log_nonneg (by norm_num : (1:ℝ)≤1+1/16384)).trans height
  have one : 1≤2+s.profile.deficit := by linarith only [s.profile.deficit_nonneg]
  refine ⟨p,z,r,norm,mass,pos,height,hit,rank.trans ?_,width⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith only [h])) hC) gr

theorem continuation (h : ∀ ε : ℝ,0<ε → ε≤10 → Local ε) : PositiveSeedIteration.SeedContinuation := by
  intro ε he
  let e := min ε 10
  obtain ⟨α,C,hα,hC,win⟩ := h e (lt_min he (by norm_num)) (min_le_right ..)
  refine ⟨α,hα,C,ModerateSeed.γ,hC,Real.log_pos (by norm_num),le_rfl,?_⟩
  apply Filter.Eventually.of_forall
  intro N s _ rank small d
  obtain ⟨I,live,sub,price,moment⟩ := SparseStackSeed.companion_at_center d.layout d.center d.wideDens d.midDens d.large
  let E : Entry s := ⟨d,I,live,sub,price,moment⟩
  obtain ⟨V,fine,paid⟩ := win s rank small E
  exact Or.inr ⟨V,fine,weaken (by linarith only [hC]) (min_le_left ..) paid⟩

theorem all_subquarter (h : ∀ ε : ℝ,0<ε → ε≤10 → Local ε) :
    Statements.AllSubquarterBounds :=
  PositiveSeedIteration.allSubquarter_of_seedContinuation (continuation h)

theorem interval_sets (h : ∀ ε : ℝ,0<ε → ε≤10 → Local ε) :
    ∀ s : ℝ,s<1/4 → IntervalBounds.SetBound s :=
  fun s hs => (IntervalBounds.setBound_iff s).2 (all_subquarter h s hs)

end R3.QuarterInterval
