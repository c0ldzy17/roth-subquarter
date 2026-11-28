import R3.PhysicalFullEpoch
import R3.ResetOrderEnvelope
import R3.ModerateWidth

/-! Radius accounting across all boundedly many rich source restarts.
Every rich discard leaves the carrier unchanged. Each cold transition
pays the same fixed-rank divisor, regardless of its position in the run. -/
open Finset
namespace R3.PromotionRadiusClock
open PhysicalChart ColdPhysicalState ColdEpoch PhysicalColdResult PromotionSchedule
open FinePhysicalShell (narrowCost)
open CarrierClock (budget)
open PhysicalUpperDescent (steps)
variable {n : ℕ} [NeZero n]

/-- A rich source update may change the law while preserving the carrier. -/
def Block (H k : ℕ) (a z : Node n) : Prop :=
  ∃ (x : Node n) (i : ℕ), x.C=a.C ∧ i≤k ∧ Trace (PhysicalColdRepeat.Edge H) i x z

theorem trace_geometry {H k m : ℕ} {a z : Node n} (tr : Trace (Block H k) m a z) :
    ∃ i≤m*k, z.C.rank=a.C.rank ∧
      z.C.radius=a.C.radius/(narrowCost a.C.rank (budget a.C.rank H):ℝ)^i := by
  induction tr with
  | nil x => exact ⟨0,by simp,rfl,by simp⟩
  | @snoc m a b z tr edge ih =>
    obtain ⟨i,ik,br,bd⟩ := ih
    obtain ⟨x,j,hx,jk,path⟩ := edge
    obtain ⟨zr,zd⟩ := physical path
    rw [hx,br] at zr
    rw [hx,br,bd] at zd
    refine ⟨i+j,?_,zr,?_⟩
    · rw [Nat.add_mul,one_mul]; omega
    · rw [pow_add,←div_div]; exact zd
where
  physical {i : ℕ} {x z : Node n} (path : Trace (PhysicalColdRepeat.Edge H) i x z) :=
    PhysicalColdResult.path_geometry path

theorem block_bound {M : ℕ} {t G K L a₀ : ℝ} (c : ℝ)
    (tmax : t≤ResetOrderEnvelope.bound c M) (g1 : 1<G) (kp : 0<K) (ha : 0<a₀) (kl : K≤L) :
    steps t+1+horizon G K a₀≤steps (ResetOrderEnvelope.bound c M)+1+horizon G L a₀ := by
  have gpos := Real.log_pos g1
  have st : steps t≤steps (ResetOrderEnvelope.bound c M) := by unfold steps; apply Nat.ceil_mono; linarith
  have ht : horizon G K a₀≤horizon G L a₀ := by
    unfold horizon
    gcongr
  omega

noncomputable def duration (H t : ℕ) (G a₀ : ℝ) : ℝ :=
  (H:ℝ)*(t+3+(1+|Real.log a₀|)/Real.log G)

noncomputable def divisorFee (H : ℕ) : ℝ := Real.log (4000000000000*((H:ℝ)+1))+2

/-- A single logarithmic factor pays for the total number of cold steps,
using the same fixed H=M+1 that limits the accepted rich trials. -/
theorem duration_bound (d H t : ℕ) {L G a₀ : ℝ} (d1 : 1≤d) (l2 : 2≤L)
    (g1 : 1<G) (ha : 0<a₀) (hl : a₀≤L) :
    ((H*(t+1+horizon G L a₀):ℕ):ℝ) ≤ duration H t G a₀*Real.log (2+(d:ℝ)*L) := by
  let X:=2+(d:ℝ)*L
  have dr : (1:ℝ)≤d := by exact_mod_cast d1
  have lp : 0<L := by linarith
  have low : 4≤X := by dsimp [X]; nlinarith only [l2,mul_le_mul_of_nonneg_right dr lp.le]
  have log1 : 1≤Real.log X := by
    have a:=Real.log_le_log (by norm_num : (0:ℝ)<4) low
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a,Real.log_two_gt_d9]
  have logL:=Real.log_le_log lp (show L≤X by dsimp [X]; nlinarith only [mul_le_mul_of_nonneg_right dr lp.le])
  have gpos:=Real.log_pos g1
  have rat : 0≤Real.log (L/a₀)/Real.log G := div_nonneg
    (Real.log_nonneg ((one_le_div ha).mpr hl)) gpos.le
  have bound : (horizon G L a₀:ℝ) ≤2+Real.log (L/a₀)/Real.log G := by
    unfold horizon; push_cast; linarith only [(Nat.ceil_lt_add_one rat).le]
  rw [Real.log_div lp.ne' ha.ne'] at bound
  have est : Real.log L-Real.log a₀≤(1+|Real.log a₀|)*Real.log X := by
    nlinarith only [logL,neg_le_abs (Real.log a₀),mul_le_mul_of_nonneg_left log1 (abs_nonneg (Real.log a₀))]
  have divs := div_le_div_of_nonneg_right est gpos.le
  have fac : (1+|Real.log a₀|)*Real.log X/Real.log G=(1+|Real.log a₀|)/Real.log G*Real.log X := by ring
  rw [fac] at divs
  unfold duration
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change (t:ℝ)+1+(horizon G L a₀:ℝ) ≤ _*Real.log X
  nlinarith only [bound,divs,mul_le_mul_of_nonneg_left log1 (show 0≤(t:ℝ)+3 by positivity)]

theorem divisor_bound (d H : ℕ) {L : ℝ} (d1 : 1≤d) (l2 : 2≤L) :
    Real.log (narrowCost d (budget d H):ℝ) ≤ divisorFee H*Real.log (2+(d:ℝ)*L) := by
  let X:=2+(d:ℝ)*L
  have dr : (1:ℝ)≤d := by exact_mod_cast d1
  have lp : 0<L := by linarith
  have low : 4≤X := by dsimp [X]; nlinarith only [l2,mul_le_mul_of_nonneg_right dr lp.le]
  have log1 : 1≤Real.log X := by
    have a:=Real.log_le_log (by norm_num : (0:ℝ)<4) low
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a,Real.log_two_gt_d9]
  have ld := Real.log_le_log (by positivity : 0<(d:ℝ)+2)
    (show (d:ℝ)+2≤X by dsimp [X]; nlinarith only [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) d),dr])
  have dp : 0<(narrowCost d (budget d H):ℝ) := by
    exact_mod_cast (show 0<narrowCost d (budget d H) by unfold narrowCost FinePhysicalShell.bandSteps budget FinePhysicalShell.scaleDiv; positivity)
  have est : (narrowCost d (budget d H):ℝ)≤(4000000000000*((H:ℝ)+1))*((d:ℝ)+2)^2 := by
    unfold narrowCost FinePhysicalShell.bandSteps budget FinePhysicalShell.scaleDiv
    push_cast
    nlinarith only [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) H,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) H)]
  have lc:=Real.log_le_log dp est
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at lc
  have fee1 : 1≤4000000000000*((H:ℝ)+1) := by linarith only [Nat.cast_nonneg (α:=ℝ) H]
  have le1 := mul_le_mul_of_nonneg_left log1 (Real.log_nonneg fee1)
  unfold divisorFee
  change _≤_*Real.log X
  norm_num only [Nat.cast_ofNat] at lc
  linarith only [lc,ld,le1]

theorem end_width (a z : Node n) (H t : ℕ) {i : ℕ} {L G a₀ : ℝ}
    (d1 : 1≤a.C.rank) (l2 : 2≤L) (g1 : 1<G) (ha : 0<a₀) (hl : a₀≤L)
    (count : i≤H*(t+1+horizon G L a₀)) (rank : z.C.rank=a.C.rank)
    (rad : z.C.radius=a.C.radius/(narrowCost a.C.rank (budget a.C.rank H):ℝ)^i) :
    z.C.logWidth ≤ a.C.logWidth+
      (duration H t G a₀*divisorFee H)*Real.log (2+(a.C.rank:ℝ)*L)^2 := by
  let D : ℝ := narrowCost a.C.rank (budget a.C.rank H)
  let X:=2+(a.C.rank:ℝ)*L
  have one : 0<narrowCost a.C.rank (budget a.C.rank H) := by
    unfold narrowCost FinePhysicalShell.bandSteps budget FinePhysicalShell.scaleDiv
    positivity
  have d1' : (1:ℝ)≤D := Nat.one_le_cast.mpr one
  have dp : 0<D := by linarith
  have formula : z.C.logWidth=a.C.logWidth+(i:ℝ)*Real.log D := by
    unfold Frame.logWidth
    rw [rad,rank,div_div_eq_mul_div,←div_mul_eq_mul_div,
      Real.log_mul (div_pos (by positivity) a.C.radius_pos).ne' (pow_pos dp _).ne',Real.log_pow]
  have elapsed := (show (i:ℝ) ≤ ((H*(t+1+horizon G L a₀):ℕ):ℝ) by exact_mod_cast count).trans
    (duration_bound a.C.rank H t d1 l2 g1 ha hl)
  have dd := divisor_bound a.C.rank H d1 l2
  have left : 0≤Real.log D := Real.log_nonneg d1'
  have right : 0≤duration H t G a₀*Real.log X := (Nat.cast_nonneg (α:=ℝ) i).trans elapsed
  have p:=mul_le_mul elapsed dd left right
  rw [formula]
  apply add_le_add_right
  nlinarith only [p]

end R3.PromotionRadiusClock
