import R3.PhysicalColdRepeat

/-! The physical order-two to order-(1+c) transition. It preserves the
fixed source and returns an actual prepared small-order state. -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.FinePhysicalShell R3.ColdFineGeometry R3.RichExtraction
open R3.MixedMoment R3.RealShiftLaw R3.PhysicalRepeatCarrier R3.ColdPhysicalState
namespace R3.PhysicalColdCross
variable {n : ℕ} [NeZero n]

def Moderate (ν : Law (ZMod n)) (W a₀ u : ℝ) (s : Node n) : Prop :=
  ∃ H : Finset (ZMod n), H.Nonempty ∧
    (∀ z∈H,Real.exp (energy W 2 (s.law ν).val/2)≤W*(s.law ν).val z) ∧
    MomentStateLevels.fraction 2 a₀*Real.exp (energy W 2 (s.law ν).val-u)≤∑ z∈H,(s.law ν).val z

def Rich (ν : Law (ZMod n)) (W K c u : ℝ) (H : ℕ) (s : Node n) : Prop :=
  ∃ (j : ℕ) (T : Finset (ZMod n)), T.Nonempty ∧ u-1<(j:ℝ) ∧ (j:ℝ)≤K ∧
    (∀ g∈T,Real.exp (j:ℝ)≤W*(s.law ν).val g ∧ W*(s.law ν).val g≤Real.exp ((j:ℝ)+1)) ∧
    ((j:ℝ)≤Real.log (W/T.card) ∧ Real.log (W/T.card)≤3*(j:ℝ)) ∧
    ∃ z : Choice s.C H s.o T W s.P K j (c/16) (1+c) (c/16) ν.val,
      Real.log (W/T.card)-j+c*j/16 ≤ energy W ((1+c)/c) (conv (RichExtraction.normalize (mask T)) z.ξ)

theorem prepare (ν : Law (ZMod n)) (s : Node n) (H : ℕ)
    {W K c a₀ u : ℝ} (hW : 0<W) (hc : 0<c) (hc' : c≤1)
    (ha : 0<a₀) (strong : a₀≤energy W 2 (s.law ν).val) (hu : 2≤u)
    (cap : ∀ z,W*ν.val z≤Real.exp K) (hP : 1≤s.P) (hK : K≤s.P)
    (num : ∀ j : ℕ,u-1<(j:ℝ) → (j:ℝ)≤K →
      2+2*Real.log (1+(j:ℝ))-Real.log (MomentStateLevels.fraction 2 a₀/2)≤c*j/16 ∧
      -(1+c)*Real.log (3/4:ℝ)≤c*j/16) :
    Moderate ν W a₀ u s ∨ Rich ν W K c u H s ∨
      ∃ y, PhysicalColdRepeat.Edge H s y ∧ y.P=(133+9/(c/16))*s.P ∧
        (u-1)/2≤PhysicalColdRepeat.strength ν W c y := by
  let a := energy W 2 (s.law ν).val
  rcases s.levels ν (t:=2) (u:=u) hW (by norm_num) ha cap strong with h|⟨j,T,ltT,ju,jk,levels,low,up⟩
  · left
    simpa only [Moderate,show (2:ℝ)-1=1 by norm_num,one_mul] using h
  let b := Real.log (W/T.card)
  obtain ⟨err,loss⟩ := num j ju jk
  have hj : 1≤(j:ℝ) := by linarith
  have jp : 0<(j:ℝ) := by linarith
  have sa : 0≤a := (ha.trans_le strong).le
  have be : b-j ≤ (j:ℝ)+c*j/16 := by
    change b≤2*((j:ℝ)+1)-(2-1)*a+2*Real.log (1+(j:ℝ))-Real.log (MomentStateLevels.fraction 2 a₀/2) at up
    nlinarith only [up,err,sa]
  have bd : b≤3*(j:ℝ) := by nlinarith only [be,mul_le_mul_of_nonneg_right hc' jp.le]
  have hx : 0<c/16 := by positivity
  have hx' : c/16≤1 := by linarith
  have hq : 1<1+c := by linarith
  obtain ⟨z⟩ := s.high ν H T ltT hW cap (fun v hv=>(levels v hv).1) jp hx hx' hq (d:=c/16)
  rcases ColdOrderChange.cross _ _ (RichExtraction.conv_nonneg ν.nonneg (norm_nonneg (mask_nonneg z.R)))
    (RichExtraction.conv_nonneg (norm_nonneg (mask_nonneg T)) z.nonneg) hW hc hc' jp.le be loss z.inner le_rfl with rich|cold
  · exact Or.inr (Or.inl ⟨j,T,ltT,ju,jk,levels,⟨low,bd⟩,z,rich⟩)
  · right; right
    have pr := (TangentBudget.general_cost (D:=3) (Pa:=s.P+(_ : ℝ)*(K-j)+b+Real.log 128)
      hP hx hx' hj (jk.trans hK) jk (jp.le.trans low) bd (le_refl _) z.uniform_price).2
    have narrow : Real.log ((z.V.window.card:ℝ)/z.R.card)≤(133+9/(c/16))*s.P := by
      convert pr using 1 <;> norm_num
    let y := ColdPhysicalState.next z (mul_nonneg (by positivity) s.pos) narrow
    exact ⟨y,⟨z.rank,z.radius,z.inside_guard,z.R,z.live,z.inside,rfl⟩,rfl,(by linarith only [ju] :
      (u-1)/2≤(j:ℝ)/2).trans cold⟩

end R3.PhysicalColdCross
