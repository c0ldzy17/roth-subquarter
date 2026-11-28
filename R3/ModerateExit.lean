import R3.ModerateSeedGain
import R3.ModerateThreshold
import R3.ModerateSeedScale

/-! The entire initial moderate branch, including its polynomial payment.
The bound is uniform over actual progression-free seed entries. -/
namespace R3.ModerateSeed
open PhysicalChart SparseFirstLevel

/-- Monotonicity of the allowed fee, retaining the same measured window and
physical hit. -/
theorem enlarge {n : ℕ} [NeZero n] {s : State n} {V : Frame n} {C C' γ ε : ℝ}
    (c : C≤C') (hp : 0≤γ) (gain : GainOn s V C γ ε) : GainOn s V C' γ ε := by
  obtain ⟨p,z,g,non,mass,pos,floor,hit,rank,width⟩ := gain
  refine ⟨p,z,g,non,mass,pos,floor,hit,rank.trans ?_,width.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (hp.trans floor)
    exact mul_le_mul_of_nonneg_right c (Real.rpow_nonneg (by linarith [s.profile.deficit_nonneg]) _)
  · gcongr

/-- The output constant depends only on the requested exponent slack. -/
theorem uniform_exit (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 200≤C ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank →
      ∀ (E : Entry s) (H : Finset (ZMod (2*N+1))), H.Nonempty →
      ((1/128:ℝ)*(2+s.profile.deficit)^(-(ε/100))≤κ E H) →
      (∀x∈H, Real.exp (Real.log (17/16:ℝ)/2)≤E.response x) →
      ∃ V, FinePhysicalShell.Fine V ∧ GainOn s V C γ ε := by
  let v := ε/100
  have vp : 0<v := by dsimp [v]; positivity
  obtain ⟨K,k1,scale⟩ := ModeratePhysicalPrice.seed_scale v vp
  refine ⟨max 200 (payment K v),le_max_left _ _,?_⟩
  intro N s d1 E H hn mass lo
  have l2 : 2≤2+s.profile.deficit := by linarith [s.profile.deficit_nonneg]
  have hκ : 0<κ E H := lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)) mass
  obtain ⟨unit,_,err,clock⟩ := scale (A E) H l2 mass (show e E H=κ E H/(2048*(J s:ℝ)) from rfl)
    (set_ratio E H lo)
  obtain ⟨V,fine,gain⟩ := pay E H hn hκ lo (ε:=ε) k1 vp (by dsimp [v]; linarith only [hε]) d1 unit err clock
  exact ⟨V,fine,enlarge (le_max_right _ _) (Real.log_nonneg (by norm_num : (1:ℝ)≤1+1/16384)) gain⟩

/-- In the fixed-mass escape alternative, sufficiently low density makes
the incoming mass adequate for every exponent slack. -/
theorem constant_exit (ε : ℝ) (he : 0<ε) :
    ∃ α C : ℝ, 0<α ∧ 200≤C ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank → s.density<α →
      ∀ (E : Entry s) (H : Finset (ZMod (2*N+1))), H.Nonempty →
      (1/4194304:ℝ)≤κ E H → (∀x∈H,(33/32:ℝ)≤E.response x) →
      ∃ V, FinePhysicalShell.Fine V ∧ GainOn s V C γ ε := by
  obtain ⟨C,hC,step⟩ := uniform_exit ε he
  refine ⟨threshold (ε/100),C,threshold_pos _,hC,?_⟩
  intro N s d1 sparse E H hn mass lo
  exact step d1 E H hn ((constant_mass s (by positivity) sparse).trans mass)
    (fun x hx => contrast_33.trans (lo x hx))

end R3.ModerateSeed
