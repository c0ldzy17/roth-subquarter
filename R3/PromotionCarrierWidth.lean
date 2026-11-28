import R3.PromotionRadiusClock
import R3.PhysicalEntryNode

/-! The width ledger from a literal first sparse entry to an arbitrary
terminal mark, using a fixed guard H=M+1 at every intermediate update. -/

namespace R3.PromotionRadiusClock
open PhysicalChart SparseFirstLevel ColdPhysicalState ColdEpoch PhysicalUpperDescent PromotionSchedule

noncomputable def maxSteps (c : ℝ) (M : ℕ) := steps (ResetOrderEnvelope.bound c M)
noncomputable def callLength (c : ℝ) (M : ℕ) (L a₀ : ℝ) :=
  maxSteps c M+1+horizon (1/(4*c)) L a₀
noncomputable def price (c : ℝ) (M : ℕ) (a₀ : ℝ) :=
  150+duration (M+1) (maxSteps c M) (1/(4*c)) a₀*divisorFee (M+1)

theorem growth {c : ℝ} (hc : 0<c) (hc' : c≤1/16) : 1<1/(4*c) :=
  (one_lt_div (by positivity : 0<4*c)).mpr (by linarith)

theorem price_nonneg {c a₀ : ℝ} (M : ℕ) (hc : 0<c) (hc' : c≤1/16) :
    0≤price c M a₀ := by
  have g:=Real.log_pos (growth hc hc')
  have z : 0≤Real.log (4000000000000*((((M+1):ℕ):ℝ)+1)) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) (M+1); linarith)
  unfold price duration divisorFee
  positivity

theorem charge_epoch {n : ℕ} [NeZero n] {c a₀ L K t : ℝ} {M i : ℕ} {s x z : Node n}
    (hc : 0<c) (hc' : c≤1/16) (kp : 0<K) (ha : 0<a₀) (kl : K≤L)
    (tmax : t≤ResetOrderEnvelope.bound c M) (same : x.C=s.C)
    (time : i≤steps t+1+horizon (1/(4*c)) K a₀)
    (run : Trace (PhysicalColdRepeat.Edge (M+1)) i x z) :
    Block (M+1) (callLength c M L a₀) s z :=
  ⟨x,i,same,time.trans (block_bound c tmax (growth hc hc') kp ha kl),run⟩

/-- Rank and width to feed directly to the physical moderate or rich
sampler. The constants and H are independent of the density and modulus. -/
theorem from_entry {c a₀ : ℝ} {M j N : ℕ} {s : State (2*N+1)} (E : Entry s)
    (hc : 0<c) (hc' : c≤1/16) (ha : 0<a₀) (hal : a₀≤2+s.profile.deficit)
    (d1 : 1≤s.frame.rank) (jm : j≤M+1) {out : Node (2*N+1)}
    (run : Trace (Block (M+1) (callLength c M (2+s.profile.deficit) a₀)) j (PhysicalEntryNode.state E) out) :
    out.C.rank=s.frame.rank ∧ out.C.logWidth ≤ s.frame.logWidth+
      price c M a₀*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 := by
  let L:=2+s.profile.deficit
  let H:=M+1
  let D:=s.frame.rank
  let X:=2+(D:ℝ)*L
  have lp : 2≤L := by dsimp [L]; linarith only [s.profile.deficit_nonneg]
  have l0 : 0≤L := by linarith
  have dr : (1:ℝ)≤D := by exact_mod_cast d1
  have lg1 : 1≤Real.log X := by
    have l4 : 4≤X := by dsimp [X]; nlinarith only [lp,mul_le_mul_of_nonneg_right dr l0]
    have a:=Real.log_le_log (by norm_num : (0:ℝ)<4) l4
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a,Real.log_two_gt_d9]
  have dlog : Real.log (2+(D:ℝ))≤Real.log X := Real.log_le_log (by positivity) (by
    dsimp [X]
    nlinarith only [mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg (α:=ℝ) D),dr])
  have ini:=SampleGeometryCost.sample_logWidth E.seed.layout
  change (PhysicalEntryNode.state E).C.logWidth ≤ s.frame.logWidth+150*Real.log (2+(D:ℝ)) at ini
  obtain ⟨i,cnt,rank,rad⟩:=trace_geometry run
  have wd:=end_width (PhysicalEntryNode.state E) out H (maxSteps c M) d1 lp (growth hc hc') ha hal
    (cnt.trans (Nat.mul_le_mul_right _ jm)) rank rad
  refine ⟨rank,?_⟩
  change out.C.logWidth≤(PhysicalEntryNode.state E).C.logWidth+
    (duration H (maxSteps c M) (1/(4*c)) a₀*divisorFee H)*Real.log X^2 at wd
  change out.C.logWidth≤s.frame.logWidth+
    (150+duration H (maxSteps c M) (1/(4*c)) a₀*divisorFee H)*Real.log X^2
  nlinarith only [wd,ini,dlog,lg1,sq_nonneg (Real.log X-1)]

end R3.PromotionRadiusClock
