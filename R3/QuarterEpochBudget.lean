import R3.QuarterEpochFactor

/-! A common entropy reserve and cap across every permitted rich restart.
The maximal number of epochs, all order constants and the initial quadratic
reserve are accounted for before taking the limit in L. -/

open Filter R3.PhysicalFullEpoch
namespace R3.QuarterEpochBudget

noncomputable def resets (ε : ℝ) : ℕ := ⌈1/(ε/20)⌉₊+1

theorem reset_count {ε : ℝ} (hε : 0<ε) : 1≤(resets ε:ℝ)*(ε/20) := by
  have d : 0<ε/20 := by positivity
  apply (div_le_iff₀ d).mp
  unfold resets
  push_cast
  linarith only [Nat.le_ceil (1/(ε/20))]

theorem choose {ε : ℝ} (hε : 0<ε) (M : ℕ) :
    ∃ c : ℝ,0<c ∧ c≤1/16 ∧ ((M+1:ℕ):ℝ)*PhysicalFullEpoch.slope c≤ε/40 := by
  obtain ⟨c,hc,hs,s⟩ := PromotionSchedule.choose_small_order (M+1) (δ:=ε/20) (by positivity)
  refine ⟨c,hc,hs,?_⟩
  unfold PhysicalFullEpoch.slope
  linarith only [s]

theorem walk {c a₀ L : ℝ} {M m : ℕ} (hc : 0<c) (hc' : c≤1/16) (ha : 0<a₀)
    (hl : 1≤L) (K P : ℕ→ℝ) (ord : ℕ→ℕ)
    (pr : 0≤P 0) (initial : P 0≤128*L^2)
    (nn : ∀ i<m,0≤K i) (ks : ∀ i<m,K i≤L) (orders : ∀ i<m,ord i≤ResetOrderEnvelope.bound c M)
    (pn : ∀ i<m,0≤P i) (step : ∀ i<m,P (i+1)≤factor (ord i) c (K i) a₀*P i) :
    P m≤128*L^2 * (coefficient c a₀ M*L^PhysicalFullEpoch.slope c)^m := by
  let D := coefficient c a₀ M*L^PhysicalFullEpoch.slope c
  have d0 : 0≤D := mul_nonneg (le_trans zero_le_one (coefficient_one hc M))
    (Real.rpow_nonneg (le_trans zero_le_one hl) _)
  have w : ∀ i≤m,P i≤128*L^2*D^i := by
    intro i
    induction i with
    | zero => intro _; simpa using initial
    | succ i ih =>
      intro hh
      have inb : i<m := by omega
      have paid := step i inb
      have fb := factor_bound hc hc' ha hl (nn _ inb) (ks _ inb) (orders _ inb)
      calc
        _ ≤ D*P i := paid.trans (mul_le_mul_of_nonneg_right fb (pn _ inb))
        _ ≤ D*(128*L^2*D^i) := mul_le_mul_of_nonneg_left (ih (by omega)) d0
        _ = _ := by rw [pow_succ]; ring
  exact w m le_rfl

theorem uniform_budget {ε c a₀ : ℝ} (hε : 0<ε) (hc : 0<c) (hc' : c≤1/16) (ha : 0<a₀)
    (M : ℕ) (slope_fee : ((M+1:ℕ):ℝ)*PhysicalFullEpoch.slope c≤ε/40) :
    ∀ᶠ L : ℝ in atTop, ∀ m≤M+1, ∀ (K P : ℕ→ℝ) (ord : ℕ→ℕ),
      0≤P 0 → P 0≤128*L^2 → (∀ i<m,0≤K i) → (∀ i<m,K i≤L) →
      (∀ i<m,ord i≤ResetOrderEnvelope.bound c M) → (∀ i<m,0≤P i) →
      (∀ i<m,P (i+1)≤factor (ord i) c (K i) a₀*P i) → P m≤L^(2+ε/20) := by
  let C := coefficient c a₀ M
  let θ := PhysicalFullEpoch.slope c
  have cc : 1≤C := coefficient_one hc M
  have th : 0≤θ := slope_nonneg hc hc'
  have e : 0<ε/40 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop e).eventually_ge_atTop (128*C^(M+1))] with L l1 growth
  intro m hm K P ord pr init nn ks orders pn step
  have lo : 0<L := zero_lt_one.trans_le l1
  have f1 : 1≤C*L^θ := one_le_mul_of_one_le_of_one_le cc (Real.one_le_rpow l1 th)
  have h := walk hc hc' ha l1 K P ord pr init nn ks orders pn step
  apply h.trans
  calc
    _ ≤ 128*L^2*(C*L^θ)^(M+1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ f1 hm) (by positivity)
    _ = (128*C^(M+1))*L^(2+((M+1:ℕ):ℝ)*θ) := by
      rw [Real.rpow_add lo]
      rw [mul_comm ((M+1:ℕ):ℝ) θ,Real.rpow_mul lo.le]
      simp only [Real.rpow_natCast,Real.rpow_two,mul_pow]
      ring
    _ ≤ L^(ε/40)*L^(2+((M+1:ℕ):ℝ)*θ) := mul_le_mul_of_nonneg_right growth (Real.rpow_nonneg lo.le _)
    _ = L^(ε/40+(2+((M+1:ℕ):ℝ)*θ)) := (Real.rpow_add lo _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le l1 (by linarith only [slope_fee])

theorem cap_preserved {L s : ℝ} (l2 : 2≤L) (s0 : 0≤s) (cheap : s≤1/2)
    (K : ℕ→ℝ) {m : ℕ} (initial : K 0≤L)
    (step : ∀ i<m,K (i+1)≤1+s*K i) : ∀ i≤m, K i≤L := by
  intro i
  induction i with
  | zero => exact fun _=>initial
  | succ i ih =>
    intro bound
    have up := mul_le_mul_of_nonneg_left (ih (by omega)) s0
    have d := mul_le_mul_of_nonneg_right cheap (by linarith : 0≤L)
    linarith only [step i (by omega),up,d,l2]

theorem eventual_cap_scale {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ L : ℝ in atTop,2≤L ∧ 0≤L^(-δ) ∧ L^(-δ)≤1/2 := by
  filter_upwards [eventually_ge_atTop (2:ℝ),(tendsto_rpow_atTop hd).eventually_ge_atTop 2] with L l2 lr
  have hL : 0<L := by linarith
  rw [Real.rpow_neg hL.le]
  exact ⟨l2,inv_nonneg.mpr (Real.rpow_nonneg hL.le _),by
    rw [one_div]; exact inv_anti₀ (by norm_num) lr⟩

end R3.QuarterEpochBudget
