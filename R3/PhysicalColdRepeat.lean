import R3.ColdPhysicalState
import R3.ColdEpoch
import R3.PhysicalColdConstants

/-! One complete persistent-order call on actual epoch states. It either
exposes a true moderate mark or a true rich convolution, or produces a genuine
next frame on which the energy has multiplied by at least 1/(4c). -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.FinePhysicalShell R3.ColdFineGeometry R3.RichExtraction
open R3.MixedMoment R3.RealShiftLaw R3.PhysicalRepeatCarrier R3.ColdPhysicalState
namespace R3.PhysicalColdRepeat
variable {n : ℕ} [NeZero n]

noncomputable def strength (ν : Law (ZMod n)) (W c : ℝ) (s : Node n) :=
  energy W (1+c) (s.law ν).val

def Moderate (ν : Law (ZMod n)) (W c a₀ u : ℝ) (s : Node n) : Prop :=
  ∃ H : Finset (ZMod n), H.Nonempty ∧
    (∀ z∈H,Real.exp (strength ν W c s/2)≤W*(s.law ν).val z) ∧
    MomentStateLevels.fraction (1+c) a₀*Real.exp (c*(strength ν W c s-u))≤∑ z∈H,(s.law ν).val z

def Rich (ν : Law (ZMod n)) (W K c u : ℝ) (H : ℕ) (s : Node n) : Prop :=
  ∃ (j : ℕ) (T : Finset (ZMod n)), T.Nonempty ∧ u-1<(j:ℝ) ∧ (j:ℝ)≤K ∧
    (∀ g∈T,Real.exp (j:ℝ)≤W*(s.law ν).val g ∧ W*(s.law ν).val g≤Real.exp ((j:ℝ)+1)) ∧
    ((j:ℝ)≤Real.log (W/T.card) ∧ Real.log (W/T.card)≤3*(j:ℝ)) ∧
    ∃ z : Choice s.C H s.o T W s.P K j (1/2) (1+c) (c/16) ν.val,
      Real.log (W/T.card)-j+c*j/16 ≤ energy W ((1+c)/c) (conv (RichExtraction.normalize (mask T)) z.ξ)

def Edge (H : ℕ) (s y : Node n) : Prop :=
  y.C.rank=s.C.rank ∧ y.C.radius=s.C.radius/(narrowCost s.C.rank (CarrierClock.budget s.C.rank H):ℕ) ∧
    y.C.window⊆ColdFineGeometry.guard s.C H ∧
    ∃ R : Finset (ZMod n),R.Nonempty ∧ R⊆y.C.window ∧ y.aux.val=RichExtraction.normalize (mask R)

theorem call (ν : Law (ZMod n)) (s : Node n) (H : ℕ)
    {W K c a₀ u : ℝ} (hW : 0<W) (hc : 0<c) (hc' : c≤1/16)
    (h0 : 0<a₀) (strength0 : a₀≤strength ν W c s) (hu : 2≤u)
    (cap : ∀z,W*ν.val z≤Real.exp K) (budget : Feasible c a₀ u K s.P) :
    Moderate ν W c a₀ u s ∨ Rich ν W K c u H s ∨
      ∃ y, Edge H s y ∧ y.P=(1+3*c)*s.P ∧
        (1/(4*c))*strength ν W c s ≤ strength ν W c y := by
  let t := 1+c
  let a := strength ν W c s
  let θ := MomentStateLevels.fraction t a₀
  have ht : 1<t := by dsimp [t]; linarith
  have hc0 : 0≤c := hc.le
  have sa : 0≤a := (h0.trans_le strength0).le
  rcases s.levels ν (t:=t) (u:=u) hW ht h0 cap strength0 with h|⟨j,T,ltT,ju,jk,levels,low,up⟩
  · left
    simpa only [Moderate,strength,t,add_sub_cancel_left] using h
  let b := Real.log (W/T.card)
  obtain ⟨err,loss,size,room⟩ := budget j ju jk
  have hj : 0<(j:ℝ) := by linarith
  have est := ColdOrderChange.bin_estimates ht hj.le sa low up err
  have tm : t-1=c := by dsimp [t]; ring
  rw [tm] at est
  have old : a≤(4/3)*(j:ℝ) := by
    apply (mul_le_mul_iff_of_pos_left hc).mp
    nlinarith only [est.2.1, mul_pos hc hj]
  have bd : b≤3*(j:ℝ) := est.2.2.trans (mul_le_mul_of_nonneg_right (by dsimp [t]; linarith) hj.le)
  have be : b-j≤c*j+c*j/16 := by linarith only [est.1]
  have hcq : 1<1+c := by linarith
  obtain ⟨z⟩ := s.high ν H T ltT hW cap (fun v hv => (levels v hv).1)
    hj (by norm_num : (0:ℝ)<1/2) (by norm_num) hcq (d:=c/16)
  rcases ColdOrderChange.small _ _ (RichExtraction.conv_nonneg ν.nonneg (norm_nonneg (mask_nonneg z.R)))
    (RichExtraction.conv_nonneg (norm_nonneg (mask_nonneg T)) z.nonneg) hW hc hc' hj.le old be loss
    z.inner le_rfl with rich|cold
  · exact Or.inr (Or.inl ⟨j,T,ltT,ju,jk,levels,⟨low,bd⟩,z,rich⟩)
  · right; right
    have pr := TangentBudget.small_cost s.pos hj hc size be (by linarith only [room,bd] :
      b+Real.log 128≤c*s.P/4) z.uniform_price
    let y := ColdPhysicalState.next z (mul_nonneg (by linarith) s.pos) pr
    exact ⟨y,⟨z.rank,z.radius,z.inside_guard,z.R,z.live,z.inside,rfl⟩,rfl,cold⟩

end R3.PhysicalColdRepeat
