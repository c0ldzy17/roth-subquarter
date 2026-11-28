import R3.QuarterEpochBudget

/-! An induction invariant for the finite restart loop and a physical
epoch search whose entropy charge is uniform over all permitted initial orders. -/

open Filter Finset R3.PhysicalChart R3.RealShiftLaw R3.ColdPhysicalState R3.MixedMoment
open R3.PhysicalUpperDescent R3.PhysicalFullEpoch R3.ColdEpoch R3.PromotionSchedule
namespace R3.QuarterEpochBudget

noncomputable def allowance (c a₀ : ℝ) (M : ℕ) (L : ℝ) (i : ℕ) :=
  128*L^2 * (coefficient c a₀ M*L^PhysicalFullEpoch.slope c)^i

theorem allowance_zero (c a₀ L : ℝ) (M : ℕ) : allowance c a₀ M L 0=128*L^2 := by simp [allowance]

theorem allowance_step {c a₀ L K P : ℝ} {M t : ℕ} (hc : 0<c) (hc' : c≤1/16)
    (ha : 0<a₀) (hl : 1≤L) (k0 : 0≤K) (kl : K≤L) (ord : t≤ResetOrderEnvelope.bound c M)
    (i : ℕ) (hp : 0≤P) (paid : P≤allowance c a₀ M L i) :
    factor t c K a₀*P≤allowance c a₀ M L (i+1) := by
  let D := coefficient c a₀ M * L^PhysicalFullEpoch.slope c
  have pos : 0≤D := mul_nonneg (zero_le_one.trans (coefficient_one hc M))
    (Real.rpow_nonneg (zero_le_one.trans hl) _)
  have bound := mul_le_mul (factor_bound hc hc' ha hl k0 kl ord) paid hp pos
  apply bound.trans_eq
  unfold allowance
  rw [pow_succ]
  ring

theorem eventual_allowance {ε c a₀ : ℝ} (hε : 0<ε) (hc : 0<c) (hc' : c≤1/16)
    (M : ℕ) (slope_fee : ((M+1:ℕ):ℝ)*PhysicalFullEpoch.slope c≤ε/40) :
    ∀ᶠ L : ℝ in atTop,∀ i≤M+1,allowance c a₀ M L i≤L^(2+ε/20) := by
  let C := coefficient c a₀ M
  let θ := PhysicalFullEpoch.slope c
  have cc : 1≤C := coefficient_one hc M
  have th : 0≤θ := slope_nonneg hc hc'
  have e : 0<ε/40 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop e).eventually_ge_atTop (128*C^(M+1))] with L l1 growth
  intro i hi
  have lo : 0<L := zero_lt_one.trans_le l1
  have f1 : 1≤C*L^θ := one_le_mul_of_one_le_of_one_le cc (Real.one_le_rpow l1 th)
  calc
    _ ≤ 128*L^2*(C*L^θ)^(M+1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ f1 hi) (by positivity)
    _ = (128*C^(M+1))*L^(2+((M+1:ℕ):ℝ)*θ) := by
      rw [Real.rpow_add lo,mul_comm ((M+1:ℕ):ℝ) θ,Real.rpow_mul lo.le]
      simp only [Real.rpow_natCast,Real.rpow_two,mul_pow]
      ring
    _ ≤ L^(ε/40)*L^(2+((M+1:ℕ):ℝ)*θ) := mul_le_mul_of_nonneg_right growth (Real.rpow_nonneg lo.le _)
    _ = L^(ε/40+(2+((M+1:ℕ):ℝ)*θ)) := (Real.rpow_add lo _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le l1 (by linarith only [slope_fee])

def Call (L c δ a₀ : ℝ) (t : ℕ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (ν : Law (ZMod n)) (start : Node n) (H : ℕ) (W K : ℝ),
    0<W → K≤L → L^2≤start.P → a₀≤energy W t (start.law ν).val → (∀ z,W*ν.val z≤Real.exp K) →
    ∃ i≤steps t+1+horizon (1/(4*c)) K a₀, ∃ s : Node n,
      Trace (PhysicalColdRepeat.Edge H) i start s ∧ L^2≤s.P ∧ s.P≤factor t c K a₀*start.P ∧
      Mark ν W K t c a₀ δ L H s

theorem bounded_calls {c δ a₀ : ℝ} (hc : 0<c) (hc' : c≤1/16) (hδ : 0<δ)
    (ha : 0<a₀) (M : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ t∈Icc 2 (ResetOrderEnvelope.bound c M),Call L c δ a₀ t := by
  apply (Filter.eventually_all_finset _).2
  intro t ht
  exact PhysicalFullEpoch.search (by exact_mod_cast (mem_Icc.mp ht).1 : (2:ℝ)≤t) hc hc' hδ ha

theorem priced_search {ε c δ a₀ : ℝ} (hε : 0<ε) (hc : 0<c) (hc' : c≤1/16)
    (hδ : 0<δ) (ha : 0<a₀) (M : ℕ) (slope_fee : ((M+1:ℕ):ℝ)*PhysicalFullEpoch.slope c≤ε/40) :
    ∀ᶠ L : ℝ in atTop, ∀ r≤M, ∀ t∈Icc 2 (ResetOrderEnvelope.bound c M),
    ∀ (n : ℕ) [NeZero n] (ν : Law (ZMod n)) (start : Node n) (H : ℕ) (W K : ℝ),
      0<W → 0≤K → K≤L → L^2≤start.P → start.P≤allowance c a₀ M L r →
      a₀≤energy W t (start.law ν).val → (∀ z,W*ν.val z≤Real.exp K) →
      ∃ i≤steps t+1+horizon (1/(4*c)) K a₀, ∃ s : Node n,
        Trace (PhysicalColdRepeat.Edge H) i start s ∧ L^2≤s.P ∧
        s.P≤allowance c a₀ M L (r+1) ∧ s.P≤L^(2+ε/20) ∧ Mark ν W K t c a₀ δ L H s := by
  filter_upwards [eventually_ge_atTop (1:ℝ),bounded_calls hc hc' hδ ha M,
    eventual_allowance (a₀:=a₀) hε hc hc' M slope_fee] with L l1 calls costs
  intro r rm t ht n inst ν s H W K hW k0 kl reserve price strength cap
  obtain ⟨i,hi,v,path,low,paid,mark⟩ := calls t ht n ν s H W K hW kl reserve strength cap
  have p := paid.trans (allowance_step hc hc' ha l1 k0 kl (mem_Icc.mp ht).2 r s.pos price)
  exact ⟨i,hi,v,path,low,p,p.trans (costs (r+1) (by omega)),mark⟩

end R3.QuarterEpochBudget
