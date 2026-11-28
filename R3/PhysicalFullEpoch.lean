import R3.PhysicalUpperEpoch
import R3.TraceFirstEpoch

/-! A complete fixed-source search at every real starting order at least two. The prefix,
crossing and persistent suffix share a single trace on the physical carriers, including
the entropy reserve and the original marks. -/
open Filter Finset R3.RealShiftLaw R3.ColdPhysicalState R3.MixedMoment R3.PromotionSchedule
open R3.ColdEpoch R3.PhysicalUpperDescent
namespace R3.PhysicalFullEpoch

noncomputable def slope (c : ℝ) := Real.log (1+3*c)/Real.log (1/(4*c))
noncomputable def factor (t c K a₀ : ℝ) : ℝ :=
  maxFee t ^ steps t * ((133+9/(c/16))*max 1 ((K/a₀)^slope c))

def Mark {n : ℕ} [NeZero n] (ν : Law (ZMod n)) (W K t c a₀ δ L : ℝ)
    (H : ℕ) (s : Node n) : Prop :=
  (∃ i≤steps t, let v := descend t i
    2<v ∧ a₀≤energy W v (s.law ν).val ∧
    (Moderate ν W v a₀ (cutoff v δ L) s ∨ Rich ν W K v (cutoff v δ L) H s)) ∨
  (a₀≤energy W 2 (s.law ν).val ∧
    (PhysicalColdCross.Moderate ν W a₀ (cutoff (1+c) δ L) s ∨
     PhysicalColdCross.Rich ν W K c (cutoff (1+c) δ L) H s)) ∨
  (a₀≤PhysicalColdRepeat.strength ν W c s ∧
    (PhysicalColdRepeat.Moderate ν W c a₀ (cutoff (1+c) δ L) s ∨
     PhysicalColdRepeat.Rich ν W K c (cutoff (1+c) δ L) H s))

theorem search {t c δ a₀ : ℝ} (ht : 2≤t) (hc : 0<c) (hc' : c≤1/16) (hδ : 0<δ) (ha : 0<a₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) [NeZero n] (ν : Law (ZMod n)) (start : Node n) (H : ℕ) (W K : ℝ),
    0<W → K≤L → L^2≤start.P → a₀≤energy W t (start.law ν).val → (∀ z,W*ν.val z≤Real.exp K) →
    ∃ i≤steps t+1+horizon (1/(4*c)) K a₀, ∃ s : Node n,
      Trace (PhysicalColdRepeat.Edge H) i start s ∧ L^2≤s.P ∧ s.P≤factor t c K a₀*start.P ∧
      Mark ν W K t c a₀ δ L H s := by
  filter_upwards [PhysicalUpperDescent.search ht hδ ha,TraceFirstEpoch.search hc hc' hδ ha] with L upper lower
  intro n inst ν start H W K hW hK hP strong cap
  obtain ⟨i,hi,s,path,active,price,ex⟩ := upper n ν start H W K hW hK hP strong cap
  let B := 133+9/(c/16)
  let C := max 1 ((K/a₀)^slope c)
  have b1 : 1≤B := by
    have q : 0<9/(c/16) := by positivity
    dsimp [B]
    linarith only [q]
  have c1 : 1≤C := le_max_left ..
  have fee1 : 1≤maxFee t := by
    unfold maxFee
    have h : 0≤∑ i∈range (steps t), |stepCost (descend t i)| := by positivity
    linarith only [h]
  have mul1 : 1≤B*C := one_le_mul_of_one_le_of_one_le b1 c1
  have price' : s.P≤maxFee t^steps t*start.P := price.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ fee1 hi) start.pos)
  have priced : s.P≤factor t c K a₀*start.P := by
    unfold factor
    exact price'.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (pow_nonneg (maxFee_nonneg t) _) mul1) start.pos)
  have small (two : descend t i=2) :
      ∃ k≤steps t+1+horizon (1/(4*c)) K a₀, ∃ z : Node n, Trace (PhysicalColdRepeat.Edge H) k start z ∧
        L^2≤z.P ∧ z.P≤factor t c K a₀*start.P ∧ Mark ν W K t c a₀ δ L H z := by
    have st : a₀≤energy W 2 (s.law ν).val := two ▸ active.1
    rcases lower n ν s H W K hW hK active.2 st cap with m|r|⟨y,edge,py,k,hk,z,tr,base,_,_,sz,pz,trig⟩
    · exact ⟨i,by omega,s,path,active.2,priced,Or.inr (Or.inl ⟨st,Or.inl m⟩)⟩
    · exact ⟨i,by omega,s,path,active.2,priced,Or.inr (Or.inl ⟨st,Or.inr r⟩)⟩
    · refine ⟨i+1+k,by omega,z,trace_extend (path.snoc edge) tr,base,?_,Or.inr (Or.inr ⟨sz,trig⟩)⟩
      calc
        z.P ≤ C*y.P := pz.trans (mul_le_mul_of_nonneg_right (le_max_right ..) y.pos)
        _ = (B*C)*s.P := by rw [py]; dsimp [B]; ring
        _ ≤ (B*C)*(maxFee t^steps t*start.P) := mul_le_mul_of_nonneg_left price' (zero_le_one.trans mul1)
        _ = factor t c K a₀*start.P := by unfold factor; dsimp [B,C]; ring
  rcases ex with eq|h
  · exact small eq
  · by_cases eq : descend t i=2
    · exact small eq
    · have hh : 2<descend t i := lt_of_le_of_ne (le_max_left ..) (Ne.symm eq)
      exact ⟨i,by omega,s,path,active.2,priced,Or.inl ⟨i,hi,hh,active.1,h⟩⟩

end R3.PhysicalFullEpoch
