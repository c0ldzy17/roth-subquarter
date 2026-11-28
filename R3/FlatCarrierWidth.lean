import R3.PromotionCarrierWidth

/-! Direct width payment for a single concatenated physical history and
the per-call logarithmic price of the fixed rich-discard guard. -/
namespace R3.PromotionRadiusClock
open PhysicalChart SparseFirstLevel ColdPhysicalState PromotionSchedule
open CarrierClock (budget)

theorem width_of_flat {c a₀ : ℝ} {M k N : ℕ} {s : State (2*N+1)} (E : Entry s)
    (hc : 0<c) (hc' : c≤1/16) (ha : 0<a₀) (hal : a₀≤2+s.profile.deficit) (d1 : 1≤s.frame.rank)
    (count : k≤(M+1)*callLength c M (2+s.profile.deficit) a₀) {z : Node (2*N+1)}
    (run : Trace (PhysicalColdRepeat.Edge (M+1)) k (PhysicalEntryNode.state E) z) :
    z.C.rank=s.frame.rank ∧ z.C.logWidth≤s.frame.logWidth+
      price c M a₀*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 := by
  let L:=2+s.profile.deficit
  let H:=M+1
  let d:=s.frame.rank
  let X:=2+(d:ℝ)*L
  have l2 : 2≤L := by dsimp [L]; linarith only [s.profile.deficit_nonneg]
  have l0 : 0≤L := by linarith only [l2]
  have dr : (1:ℝ)≤d := by exact_mod_cast d1
  have x4 : 4≤X := by dsimp [X]; nlinarith only [l2,mul_le_mul_of_nonneg_right dr l0]
  have lx : 1≤Real.log X := by
    have a:=Real.log_le_log (by norm_num : (0:ℝ)<4) x4
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a,Real.log_two_gt_d9]
  have ld := Real.log_le_log (by positivity : (0:ℝ)<2+d) (show (2:ℝ)+d≤X by
    dsimp [X]; nlinarith only [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) d),dr])
  obtain ⟨rank,rad⟩:=PhysicalColdResult.path_geometry run
  have wd:=end_width _ _ H (maxSteps c M) d1 l2 (growth hc hc') ha hal count rank rad
  have ini:=SampleGeometryCost.sample_logWidth E.seed.layout
  change (PhysicalEntryNode.state E).C.logWidth ≤ s.frame.logWidth+150*Real.log (2+(d:ℝ)) at ini
  change z.C.logWidth≤(PhysicalEntryNode.state E).C.logWidth+
    (duration H (maxSteps c M) (1/(4*c)) a₀*divisorFee H)*Real.log X^2 at wd
  refine ⟨rank,?_⟩
  change z.C.logWidth≤s.frame.logWidth+
    (150+duration H (maxSteps c M) (1/(4*c)) a₀*divisorFee H)*Real.log X^2
  nlinarith only [wd,ini,ld,lx,sq_nonneg (Real.log X-1)]

noncomputable def guardPrice (M : ℕ) : ℝ := Real.log (4000000*((M:ℝ)+2))+1

theorem guard_log (d M : ℕ) {L : ℝ} (d1 : 1≤d) (l2 : 2≤L) :
    Real.log (2*(budget d (M+1):ℝ))≤guardPrice M*Real.log (2+(d:ℝ)*L) := by
  have eq : 2*(budget d (M+1):ℝ)=(4000000*((M:ℝ)+2))*((d:ℝ)+2) := by
    unfold budget FinePhysicalShell.scaleDiv; push_cast; ring
  let X:=2+(d:ℝ)*L
  have dr : (1:ℝ)≤d := by exact_mod_cast d1
  have lp : 0≤L := by linarith
  have x4 : 4≤X := by dsimp [X]; nlinarith only [l2,mul_le_mul_of_nonneg_right dr lp]
  have lx : 1≤Real.log X := by
    have a:=Real.log_le_log (by norm_num : (0:ℝ)<4) x4
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a,Real.log_two_gt_d9]
  have ld := Real.log_le_log (by positivity : 0<(d:ℝ)+2) (show (d:ℝ)+2≤X by
    dsimp [X]; nlinarith only [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) d),dr])
  have b := Real.log_nonneg (show (1:ℝ)≤4000000*((M:ℝ)+2) by linarith only [Nat.cast_nonneg (α:=ℝ) M])
  rw [eq,Real.log_mul (by positivity) (by positivity)]
  change _ ≤ (Real.log (4000000*((M:ℝ)+2))+1)*Real.log X
  linarith only [mul_le_mul_of_nonneg_left lx b,ld]

theorem guard_positive (M : ℕ) : 0≤guardPrice M := by
  unfold guardPrice
  have h:=Real.log_nonneg (show (1:ℝ)≤4000000*((M:ℝ)+2) by linarith only [Nat.cast_nonneg (α:=ℝ) M])
  linarith

end R3.PromotionRadiusClock
