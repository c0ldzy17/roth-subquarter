import R3.PhysicalColdRepeat

/-! A bounded-order descent with actual auxiliary laws and a priced frame at every cold step. -/
open scoped BigOperators
open Finset R3.PhysicalChart R3.FinePhysicalShell R3.ColdFineGeometry R3.RichExtraction
open R3.MixedMoment R3.RealShiftLaw R3.PhysicalRepeatCarrier R3.ColdPhysicalState
namespace R3.PhysicalUpperDescent
variable {n : ℕ} [NeZero n]

noncomputable def order (t : ℝ) : ℝ := max 2 (t-1/2)
noncomputable def slopeFee (t : ℝ) : ℝ := 1/(16*order t)
noncomputable def stepCost (t : ℝ) : ℝ := 130+(t+1)+3*(t+1)/slopeFee t

def Moderate (ν : Law (ZMod n)) (W t a₀ u : ℝ) (s : Node n) : Prop :=
  ∃ H : Finset (ZMod n), H.Nonempty ∧
    (∀ z∈H,Real.exp (energy W t (s.law ν).val/2)≤W*(s.law ν).val z) ∧
    MomentStateLevels.fraction t a₀*Real.exp ((t-1)*(energy W t (s.law ν).val-u))≤∑ z∈H,(s.law ν).val z

def Rich (ν : Law (ZMod n)) (W K t u : ℝ) (H : ℕ) (s : Node n) : Prop :=
  ∃ (j : ℕ) (T : Finset (ZMod n)), T.Nonempty ∧ u-1<(j:ℝ) ∧ (j:ℝ)≤K ∧
    (∀ g∈T,Real.exp (j:ℝ)≤W*(s.law ν).val g ∧ W*(s.law ν).val g≤Real.exp ((j:ℝ)+1)) ∧
    ((j:ℝ)≤Real.log (W/T.card) ∧ Real.log (W/T.card)≤(t+1)*(j:ℝ)) ∧
    ∃ z : Choice s.C H s.o T W s.P K j (slopeFee t) (order t) (1/16) ν.val,
      Real.log (W/T.card)-j+(j:ℝ)/16 ≤ energy W ((order t)/(order t-1)) (conv (RichExtraction.normalize (mask T)) z.ξ)

theorem prepare (ν : Law (ZMod n)) (s : Node n) (H : ℕ)
    {W K t a₀ u : ℝ} (hW : 0<W) (ht : 2<t)
    (ha : 0<a₀) (strong : a₀≤energy W t (s.law ν).val) (hu : 2≤u)
    (cap : ∀ z,W*ν.val z≤Real.exp K) (hP : 1≤s.P) (hK : K≤s.P)
    (num : ∀ j : ℕ,u-1<(j:ℝ) → (j:ℝ)≤K →
      t+2*Real.log (1+(j:ℝ))-Real.log (MomentStateLevels.fraction t a₀/2)≤(1/16)*(j:ℝ) ∧
      -(order t)*Real.log (3/4:ℝ)≤(j:ℝ)/16) :
    Moderate ν W t a₀ u s ∨ Rich ν W K t u H s ∨
      ∃ y, PhysicalColdRepeat.Edge H s y ∧ y.P=stepCost t*s.P ∧
        (u-1)/4≤(order t-1)*energy W (order t) (y.law ν).val := by
  have ht' : 1<t := by linarith
  have hq₀ : 2≤order t := le_max_left .. 
  have hq : 1<order t := by linarith
  have hx : 0<slopeFee t := by unfold slopeFee; positivity
  have hx' : slopeFee t≤1 := by unfold slopeFee; apply (div_le_iff₀ (by positivity)).2; linarith
  rcases s.levels ν (t:=t) (u:=u) hW ht' ha cap strong with h|⟨j,T,ltT,ju,jk,levels,low,up⟩
  · exact Or.inl h
  let b := Real.log (W/T.card)
  obtain ⟨err,loss⟩ := num j ju jk
  have hj : 1≤(j:ℝ) := by linarith
  have jp : 0<(j:ℝ) := by linarith
  have est := ColdOrderChange.bin_estimates ht' jp.le (ha.trans_le strong).le low up err
  have be : b-j≤(t-1)*j+(j:ℝ)/16 := by linarith only [est.1]
  have bd : b≤(t+1)*(j:ℝ) := est.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) jp.le)
  obtain ⟨z⟩ := s.high ν H T ltT hW cap (fun v hv=>(levels v hv).1) jp hx hx' hq (d:=1/16)
  rcases ColdOrderChange.high _ _ (RichExtraction.conv_nonneg ν.nonneg (norm_nonneg (mask_nonneg z.R)))
    (RichExtraction.conv_nonneg (norm_nonneg (mask_nonneg T)) z.nonneg) hW ht jp.le be loss z.inner le_rfl with rich|cold
  · exact Or.inr (Or.inl ⟨j,T,ltT,ju,jk,levels,⟨low,bd⟩,z,rich⟩)
  · right; right
    have price := (TangentBudget.general_cost (D:=t+1) (Pa:=s.P+(_ : ℝ)*(K-j)+b+Real.log 128)
      hP hx hx' hj (jk.trans hK) jk (jp.le.trans low) bd (le_refl _) z.uniform_price).2
    have pos : 0≤stepCost t := by unfold stepCost; positivity
    let y := ColdPhysicalState.next z (mul_nonneg pos s.pos) price
    exact ⟨y,⟨z.rank,z.radius,z.inside_guard,z.R,z.live,z.inside,rfl⟩,rfl,
      (by linarith only [ju] : (u-1)/4≤(j:ℝ)/4).trans cold⟩

end R3.PhysicalUpperDescent
