import R3.UpperConditions

/-! All fixed-order cold descents before the order-two crossing, on a single physical path. -/
open Filter Finset R3.RealShiftLaw R3.ColdPhysicalState R3.MixedMoment R3.PromotionSchedule
namespace R3.PhysicalUpperDescent

noncomputable def steps (t : ℝ) := ⌈2*(t-2)⌉₊
noncomputable def maxFee (t : ℝ) : ℝ :=
  1+∑ i∈range (steps t), |stepCost (descend t i)|

theorem maxFee_nonneg (t : ℝ) : 0≤maxFee t := by unfold maxFee; positivity

private theorem fee_le {t : ℝ} {i : ℕ} (hi : i<steps t) : stepCost (descend t i)≤maxFee t := by
  have s : |stepCost (descend t i)|≤ ∑ k∈range (steps t), |stepCost (descend t k)| :=
    Finset.single_le_sum (f:=fun k=>|stepCost (descend t k)|) (fun _ _=>abs_nonneg _) (mem_range.mpr hi)
  unfold maxFee
  linarith only [s,le_abs_self (stepCost (descend t i))]

def Exit {n : ℕ} [NeZero n] (ν : Law (ZMod n)) (W K t a₀ δ L : ℝ) (H : ℕ) (s : Node n) : Prop :=
  t=2 ∨ Moderate ν W t a₀ (cutoff t δ L) s ∨ Rich ν W K t (cutoff t δ L) H s

theorem search {t δ a₀ : ℝ} (ht : 2≤t) (hδ : 0<δ) (ha : 0<a₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) [NeZero n] (ν : Law (ZMod n)) (start : Node n)
    (H : ℕ) (W K : ℝ), 0<W → K≤L → L^2≤start.P → a₀≤energy W t (start.law ν).val →
    (∀ z,W*ν.val z≤Real.exp K) →
    ∃ i≤steps t, ∃ s : Node n, Trace (PhysicalColdRepeat.Edge H) i start s ∧
      (a₀≤energy W (descend t i) (s.law ν).val ∧ L^2≤s.P) ∧ s.P≤maxFee t^i*start.P ∧
      Exit ν W K (descend t i) a₀ δ L H s := by
  have all : ∀ᶠ L : ℝ in atTop, ∀ i∈range (steps t), Conditions (descend t i) δ a₀ L :=
    (Filter.eventually_all_finset _).2 (fun i _=>eventually_conditions (le_max_left ..) hδ)
  filter_upwards [eventually_ge_atTop (1:ℝ),all] with L hL good
  intro n inst ν start H W K hW hK hP strong cap
  let ok := fun i (s : Node n) => a₀≤energy W (descend t i) (s.law ν).val ∧ L^2≤s.P
  let done := fun i (s : Node n) => Exit ν W K (descend t i) a₀ δ L H s
  have init : ok 0 start := by simpa only [ok,descend_zero ht] using And.intro strong hP
  have l2 : L≤L^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (show 0≤L by linarith)]
  have next_step (i : ℕ) (hi : i<steps t) (s : Node n)
      (_ : Trace (PhysicalColdRepeat.Edge H) i start s) (hs : ok i s)
      (_ : s.P≤maxFee t^i*start.P) :
      done i s ∨ ∃ y, PhysicalColdRepeat.Edge H s y ∧ ok (i+1) y ∧ y.P≤maxFee t*s.P := by
    let v := descend t i
    let u := cutoff v δ L
    have v2 : 2≤v := le_max_left ..
    by_cases eq : v=2
    · exact Or.inl (Or.inl eq)
    have hv : 2<v := lt_of_le_of_ne v2 (Ne.symm eq)
    obtain ⟨_,u2,ul,num⟩ := good i (mem_range.mpr hi)
    have newOrder : descend t (i+1)=order v := descend_succ t i
    rcases prepare ν s H hW hv ha hs.1 u2 cap (hL.trans (l2.trans hs.2)) (hK.trans (l2.trans hs.2))
      (fun j h _=>num j h) with m|r|⟨y,edge,py,grow⟩
    · exact Or.inl (Or.inr (Or.inl m))
    · exact Or.inl (Or.inr (Or.inr r))
    · right
      refine ⟨y,edge,⟨?_,hs.2.trans ?_⟩,?_⟩
      · rw [newOrder]
        have hq : 2≤order v := le_max_left ..
        have du : (order v-1)*a₀≤(u-1)/4 := by linarith only [ul]
        exact (mul_le_mul_iff_of_pos_left (by linarith only [hq] : 0<order v-1)).mp (du.trans grow)
      · rw [py]
        exact le_mul_of_one_le_left s.pos (stepCost_one v2)
      · rw [py]
        exact mul_le_mul_of_nonneg_right (fee_le hi) s.pos
  rcases ColdEpoch.bounded_prepare start (PhysicalColdRepeat.Edge H) done ok Node.P
      (maxFee_nonneg t) (steps t) init next_step with ⟨i,hi,s,tr,live,price,hit⟩|⟨s,tr,live,price⟩
  · exact ⟨i,hi.le,s,tr,live,price,hit⟩
  · exact ⟨steps t,le_rfl,s,tr,live,price,Or.inl (descend_reaches_two (Nat.le_ceil _))⟩

end R3.PhysicalUpperDescent
