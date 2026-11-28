import R3.Iteration

/-!
# Finite schedules for moment promotion

The statements here concern the scalar control of one arithmetic increment in
the fixed-exponent argument. A sifting inequality produces either a change of
moment order or a rich window. The scalar schedule itself cannot assert that
an arithmetic window with these statistics exists.
-/

open Finset
namespace R3.PromotionSchedule

/-- Weighted selection of a nonnegligible bin from total captured moment. -/
theorem select_bin {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (mass weight : ι → ℝ) (c : ℝ)
    (h : c * (∑ i ∈ s, weight i) ≤ ∑ i ∈ s, mass i) :
    ∃ i ∈ s, c * weight i ≤ mass i := by
  by_contra! hbad
  have hs := Finset.sum_lt_sum_of_nonempty hne (fun i hi => hbad i hi)
  rw [← Finset.mul_sum] at hs
  linarith

/-- Consecutive multiplicative lower and upper bounds. -/
private theorem grow_le {n : ℕ} {v : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i < n, v (i+1) ≤ b * v i) : v n ≤ b^n * v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    exact (h n (by omega)).trans ((mul_le_mul_of_nonneg_left a hb).trans_eq (by rw [pow_succ]; ring))

private theorem grow_ge {n : ℕ} {v : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i < n, b * v i ≤ v (i+1)) : b^n * v 0 ≤ v n := by
  have hh := grow_le (v := fun i => -v i) hb
    (fun i hi => by linarith [h i hi] : ∀ i < n, _)
  linarith

/-- At fixed small order, geometric growth of strength pays for every
multiplicative auxiliary-budget increase, including an empty sequence. -/
theorem small_order_block {n : ℕ} (a P : ℕ → ℝ) {G B ρ K a₀ : ℝ}
    (hG : 0 < G) (hB : 0 ≤ B) (hr : 0 ≤ ρ) (hcomp : B ≤ G^ρ)
    (ha : 0 < a₀) (hstart : a₀ ≤ a 0) (hfinal : a n ≤ K) (hP : 0 ≤ P 0)
    (strength : ∀ i < n, G*a i ≤ a (i+1)) (budget : ∀ i < n, P (i+1) ≤ B*P i) :
    (G^n ≤ K/a₀) ∧ P n ≤ (K/a₀)^ρ * P 0 := by
  have htime : G^n ≤ K/a₀ := (le_div_iff₀ ha).2 (by
    calc
      G^n*a₀ ≤ G^n*a 0 := mul_le_mul_of_nonneg_left hstart (pow_nonneg hG.le n)
      _ ≤ _ := (grow_ge hG.le strength).trans hfinal)
  refine ⟨htime, (grow_le hB budget).trans (mul_le_mul_of_nonneg_right ?_ hP)⟩
  calc
    B^n ≤ (G^ρ)^n := pow_le_pow_left₀ hB hcomp n
    _ = (G^n)^ρ := by
      rw [← Real.rpow_natCast_mul hG.le, ← Real.rpow_mul_natCast hG.le]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hG.le n) htime hr

/-- With gain 1/(4c) and update factor 1+3c, the comparison exponent is
exactly the quotient of their logarithms. -/
theorem small_order_comparison {c : ℝ} (hc : 0 < c) (hsmall : c < 1/4) :
    (1/(4*c))^(Real.log (1+3*c)/Real.log (1/(4*c))) = 1+3*c := by
  have hg : 1 < 1/(4*c) := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hgp : 0 < 1/(4*c) := by positivity
  rw [Real.rpow_def_of_pos hgp]
  have hlog : Real.log (1/(4*c)) ≠ 0 := (Real.log_pos hg).ne'
  rw [show Real.log (1/(4*c)) * (Real.log (1+3*c)/Real.log (1/(4*c))) =
    Real.log (1+3*c) by field_simp]
  exact Real.exp_log (by positivity)

/-- The sequence t, max(2,t−1/2), ... has the following closed form. -/
noncomputable def descend (t : ℝ) (j : ℕ) : ℝ := max 2 (t - j/2)

theorem descend_zero {t : ℝ} (ht : 2 ≤ t) : descend t 0 = t := by
  simp [descend, ht]

theorem descend_succ (t : ℝ) (j : ℕ) :
    descend t (j+1) = max 2 (descend t j - 1/2) := by
  unfold descend
  push_cast
  by_cases h : t - (j:ℝ)/2 ≤ 2
  · rw [max_eq_left h, max_eq_left (by linarith : t - ((j:ℝ)+1)/2 ≤ 2)]
    norm_num
  · rw [max_eq_right (le_of_not_ge h)]
    congr 1
    ring

theorem descend_reaches_two {t : ℝ} {j : ℕ} (hj : 2*(t-2) ≤ j) : descend t j = 2 := by
  exact max_eq_left (by linarith)

/-- A discarded rich window contracts the source cap up to an additive 1. -/
theorem reset_cap {n : ℕ} (K : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (hhalf : s ≤ 1/2)
    (step : ∀ i < n, K (i+1) ≤ 1 + s*K i) : K n ≤ 2 + s^n * K 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left (ih (fun i hi => step i (by omega))) hs
    have b := step n (by omega)
    rw [pow_succ]
    nlinarith

/-- After the allotted number of cap resets, another high bin (j>3) cannot
exist. The hypothesis s^n K₀≤1 is discharged by the L^−δ rule below. -/
theorem no_further_reset {n : ℕ} (K : ℕ → ℝ) {s j : ℝ} (hs : 0 ≤ s) (hhalf : s ≤ 1/2)
    (hspent : s^n*K 0 ≤ 1) (step : ∀ i < n, K (i+1) ≤ 1+s*K i)
    (hlevel : 3 < j) (hbin : j ≤ K n) : False := by
  linarith [reset_cap K hs hhalf step]


/-- The large-order fallback keeps positive strength at its lower order. The
two j/16 allowances bound the bin remainder and the additive sift error. -/
theorem high_order_fallback {t q j b a' : ℝ} (hq : 1 < q) (hj : 0 ≤ j)
    (horder : t-1/2 ≤ q) (bin : b-j ≤ (t-1)*j+j/16)
    (left : q*(1-1/(16*q))*j-(b-j)-j/16-j/16 ≤ (q-1)*a') :
    j/4 ≤ (q-1)*a' := by
  have hz : q ≠ 0 := by linarith
  have hx : q*(1-1/(16*q)) = q-1/16 := by field_simp
  rw [hx] at left
  nlinarith [mul_nonneg (sub_nonneg.mpr horder) hj]

/-- Crossing from order two to order 1+c costs only fixed constants. -/
theorem cross_order_fallback {c j b a' : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hj : 0 ≤ j)
    (bin : b-j ≤ j+c*j/16)
    (left : (1+c)*(1-c/16)*j-(b-j)-c*j/16-c*j/16 ≤ c*a') : j/2 ≤ a' := by
  apply (le_of_mul_le_mul_left ?_ hc)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) hc.le) hj]

/-- In an order-1+c fallback, the strength grows geometrically. -/
theorem small_order_fallback {c j b a a' : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/16)
    (hj : 0 ≤ j) (ha : a ≤ (4/3)*j) (bin : b-j ≤ c*j+c*j/16)
    (left : (1+c)*(1/2)*j-(b-j)-c*j/16-c*j/16 ≤ c*a') :
    (1/(4*c))*a ≤ a' := by
  have hj' : j/3 ≤ c*a' := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hj]
  have h := (div_le_iff₀ (by positivity : 0 < 4*c)).2 (by linarith : a ≤ a'*(4*c))
  simpa only [one_div, div_eq_inv_mul, mul_one] using h

/-- The integer rounding and O(j) errors in the auxiliary estimate are
isolated as inequalities which hold once the cutoff is large enough. -/
theorem small_order_budget {c j b p P P' R : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hP : 0 ≤ P) (hpj : p*j ≤ (9/4)*P) (bin : b-j ≤ (17/16)*c*j)
    (err : R ≤ c*P/4) (aux : P' ≤ P+p*(b-j)+R) : P' ≤ (1+3*c)*P := by
  have h1 := mul_le_mul_of_nonneg_left bin hp
  have h2 := mul_le_mul_of_nonneg_left hpj (by positivity : 0 ≤ (17/16:ℝ)*c)
  nlinarith [mul_nonneg hc hP]

/-- A fixed positive c can make the aggregate budget exponent arbitrarily
small, for any predetermined finite number of cap-reset phases. -/
theorem choose_small_order (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/16 ∧
      (M : ℝ)*(Real.log (1+3*c)/Real.log (1/(4*c))) ≤ δ/2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := min (1/16) (δ*Real.log 2/(12*((M:ℝ)+1)))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1/16 := min_le_left .. 
  have hc2 : c*(12*((M:ℝ)+1)) ≤ δ*Real.log 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hg : (2:ℝ) ≤ 1/(4*c) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hg' : Real.log 2 ≤ Real.log (1/(4*c)) := Real.log_le_log (by norm_num) hg
  have hp : 0 < Real.log (1/(4*c)) := hl.trans_le hg'
  have hn := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+3*c)
  refine ⟨c, hc, hc1, ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).2
  nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg M : 0 ≤ (M:ℝ)),
    mul_le_mul_of_nonneg_left hg' hδ.le]

/-- Uniform number of resets for the actual contraction s=L^−δ. -/
theorem no_further_reset_at_power {n : ℕ} (K : ℕ → ℝ) {L δ j : ℝ}
    (hL : 2 ≤ L) (hexp : 2 ≤ (n:ℝ)*δ) (hhalf : L^(-δ) ≤ 1/2)
    (hinit : K 0 ≤ 2*L) (step : ∀ i < n, K (i+1) ≤ 1+L^(-δ)*K i)
    (hlevel : 3 < j) (hbin : j ≤ K n) : False := by
  have hpos : 0 < L := by linarith
  have hs : 0 ≤ L^(-δ) := Real.rpow_nonneg hpos.le _
  apply no_further_reset K hs hhalf _ step hlevel hbin
  calc
    (L^(-δ))^n*K 0 ≤ (L^(-δ))^n*(2*L) :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hs _)
    _ = 2 * L^(1-δ*(n:ℝ)) := by
      rw [← Real.rpow_mul_natCast hpos.le, show (1-δ*(n:ℝ)) = ((-δ)*(n:ℝ))+1 by ring,
        Real.rpow_add hpos, Real.rpow_one]
      ring
    _ ≤ 2*L^(-1:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)) (by norm_num)
    _ ≤ 1 := by rw [Real.rpow_neg_one]; rw [← div_eq_mul_inv]; exact (div_le_one hpos).2 hL


/-- One phase consists of a bounded fixed-order preparation (absorbed in C),
then a possibly long small-order block before its next rich or terminal call. -/
def Epoch (Pin Pout C K a₀ G B : ℝ) : Prop :=
  ∃ n : ℕ, ∃ a P : ℕ → ℝ,
    a₀ ≤ a 0 ∧ a n ≤ K ∧ 0 ≤ P 0 ∧ P 0 ≤ C*Pin ∧ Pout ≤ P n ∧
      (∀ i < n, G*a i ≤ a (i+1)) ∧ (∀ i < n, P (i+1) ≤ B*P i)

/-- Composition of the actual multiplicative budgets through all the phases. -/
theorem epoch_budget {m : ℕ} (P : ℕ → ℝ) {C K a₀ G B ρ : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 < a₀) (hG : 0 < G) (hB : 0 ≤ B)
    (hρ : 0 ≤ ρ) (hcomp : B ≤ G^ρ)
    (history : ∀ i < m, Epoch (P i) (P (i+1)) C K a₀ G B) :
    P m ≤ (C * (K/a₀)^ρ)^m * P 0 := by
  apply grow_le (mul_nonneg hC (Real.rpow_nonneg (div_nonneg hK ha.le) _))
  intro i hi
  obtain ⟨n, a, V, hs, hfinal, h0, hin, hout, hg, hb⟩ := history i hi
  have hv := (small_order_block a V hG hB hρ hcomp ha hs hfinal h0 hg hb).2
  calc
    _ ≤ _ := hout.trans hv
    _ ≤ (K/a₀)^ρ*(C*P i) := mul_le_mul_of_nonneg_left hin (Real.rpow_nonneg (div_nonneg hK ha.le) _)
    _ = _ := by ring

/-- Starting from a quadratic auxiliary cost, the exponent charge through m
phases is at most mρ. The multiplicative constants are independent of L. -/
theorem polynomial_epoch_budget {m : ℕ} (P : ℕ → ℝ) {C K a₀ G B ρ L U D : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 < a₀) (hG : 0 < G) (hB : 0 ≤ B)
    (hρ : 0 ≤ ρ) (hcomp : B ≤ G^ρ) (hL : 0 < L) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hcap : K/a₀ ≤ U*L) (hinit : P 0 ≤ D*L^2)
    (history : ∀ i < m, Epoch (P i) (P (i+1)) C K a₀ G B) :
    P m ≤ ((C * U^ρ)^m * D) * L^(2+ρ*(m:ℝ)) := by
  have hb := epoch_budget P hC hK ha hG hB hρ hcomp history
  have hn : 0 ≤ (K/a₀)^ρ := Real.rpow_nonneg (div_nonneg hK ha.le) _
  have hv := Real.rpow_le_rpow (div_nonneg hK ha.le) hcap hρ
  rw [Real.mul_rpow hU hL.le] at hv
  have hpow := pow_le_pow_left₀ (mul_nonneg hC hn) (mul_le_mul_of_nonneg_left hv hC) m
  calc
    _ ≤ _ := hb
    _ ≤ (C*(U^ρ*L^ρ))^m*(D*L^2) :=
      (mul_le_mul_of_nonneg_left hinit (pow_nonneg (mul_nonneg hC hn) _)).trans
        (mul_le_mul_of_nonneg_right hpow (mul_nonneg hD (sq_nonneg _)))
    _ = _ := by
      rw [Real.rpow_add hL, Real.rpow_mul_natCast hL.le, Real.rpow_ofNat]
      simp only [mul_pow]
      ring

/-- A finite chain of discarded windows, retaining both its length and endpoints. -/
inductive Trace {S : Type*} (step : S → S → Prop) : ℕ → S → S → Prop
  | nil (x : S) : Trace step 0 x x
  | snoc {n : ℕ} {x y z : S} : Trace step n x y → step y z → Trace step (n+1) x z

/-- The schedule actually reaches a usable terminal output. At every
admissible state the one-phase arithmetic lemma must either supply that
output or supply an admissible discarded-window successor from a high bin. -/
theorem termination {S : Type*} (start : S) (cap : S → ℝ)
    (admissible complete : S → Prop) (step : S → S → Prop) {s : ℝ} {m : ℕ}
    (hstart : admissible start) (hs : 0 ≤ s) (hh : s ≤ 1/2)
    (hspent : s^m * cap start ≤ 1)
    (progress : ∀ x, admissible x → complete x ∨
      (3 < cap x ∧ ∃ y, step x y ∧ admissible y ∧ cap y ≤ 1+s*cap x)) :
    ∃ j ≤ m, ∃ y, Trace step j start y ∧ admissible y ∧ complete y := by
  have advance (n : ℕ) :
      (∃ j ≤ n, ∃ y, Trace step j start y ∧ admissible y ∧ complete y) ∨
      ∃ y, Trace step n start y ∧ admissible y ∧ cap y ≤ 2+s^n*cap start := by
    induction n with
    | zero =>
      right
      exact ⟨start, Trace.nil _, hstart, by simp⟩
    | succ n ih =>
      rcases ih with ⟨j,hj,y,ht,ha,hc⟩ | ⟨y,ht,ha,hcap⟩
      · exact Or.inl ⟨j, by omega, y, ht, ha, hc⟩
      rcases progress y ha with hc | ⟨_, z, hstep, hz, hsmall⟩
      · exact Or.inl ⟨n, by omega, y, ht, ha, hc⟩
      · right
        refine ⟨z, ht.snoc hstep, hz, ?_⟩
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hcap hs]
  rcases advance m with h | ⟨z, ht, ha, hcap⟩
  · exact h
  rcases progress z ha with hc | ⟨hbad, _⟩
  · exact ⟨m, le_refl _, z, ht, ha, hc⟩
  · linarith


/-- The two possible payments at a completed arithmetic step. The rich branch
records auxiliary cost P, source cap K, and retained log peak w. -/
def Payment (L δ C cost gain : ℝ) : Prop :=
  cost ≤ C*L^(2+3*δ)*gain ∨
  ∃ P K w : ℝ, P ≤ L^(2+δ) ∧ 0 ≤ K ∧ cost ≤ C*P*L^δ*K ∧
    K*L^(-δ) ≤ w ∧ w ≤ 2*gain

/-- Turning a retained rich peak into linear rank cost per actual log gain. -/
theorem payment_rank {L δ C cost gain : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hg : 0 ≤ gain)
    (pay : Payment L δ C cost gain) : cost ≤ (2*C)*L^(2+3*δ)*gain := by
  rcases pay with h | ⟨P,K,w,hP,hK,hcost,hpay,hpeak⟩
  · nlinarith [mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hL.le (2+3*δ))) hg]
  have hd : 0 < L^δ := Real.rpow_pos_of_pos hL _
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv] at hpay
  have hK' : K ≤ w*L^δ := (div_le_iff₀ hd).mp hpay
  have hprod : L^(2+δ)*L^δ*L^δ = L^(2+3*δ) := by
    rw [← Real.rpow_add hL, ← Real.rpow_add hL]
    congr 1
    ring
  calc
    cost ≤ C*P*L^δ*K := hcost
    _ ≤ C*L^(2+δ)*L^δ*K := by gcongr
    _ ≤ C*L^(2+δ)*L^δ*(w*L^δ) := by gcongr
    _ = C*L^(2+3*δ)*w := by linear_combination C*w*hprod
    _ ≤ C*L^(2+3*δ)*(2*gain) :=
      mul_le_mul_of_nonneg_left hpeak (mul_nonneg hC (Real.rpow_nonneg hL.le _))
    _ = _ := by ring

/-- The local witnesses still required from the additive-combinatorial proof.
Each step uses its own local deficit scale and a moderate or rich rank
payment. The radius assumption keeps the literal logarithmic chart loss. -/
structure LocalBounds {n : ℕ} (r : R3.Iteration.Run n) (L C γ ε logN : ℝ) : Prop where
  initial_defect : r.defect 0 ≤ L
  initial_rank : r.rank 0 ≤ C
  initial_width : 1 + r.logRadius 0 ≤ C
  gain_floor : ∀ i < n, γ ≤ r.gain i
  rank_nonneg : ∀ i ≤ n, 0 ≤ r.rank i
  local_payment : ∀ i < n, ∃ Li : ℝ, 1 ≤ Li ∧ Li ≤ L ∧
    Payment Li (ε/20) C (r.rank (i+1)-r.rank i) (r.gain i)
  radius_step : ∀ i < n, r.logRadius (i+1) ≤
    r.logRadius i + C*(Real.log (2+r.rank i*L))^2
  terminal_width : 0 ≤ 1 + r.logRadius n
  terminal_count : logN ≤ C*L + C*(r.rank n*(1+r.logRadius n))

/-- Converting the actual local budget, across its varying local Li, into
the uniform per-log-gain cost used in the outer arithmetic iteration. -/
theorem uniform_rank {n : ℕ} (r : R3.Iteration.Run n) {L C γ ε logN : ℝ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (h : LocalBounds r L C γ ε logN) (i : ℕ) (hi : i < n) :
    r.rank (i+1) ≤ r.rank i + (2*C*L^(2+ε/2))*r.gain i := by
  obtain ⟨Li,hLi,hbig,hlocal⟩ := h.local_payment i hi
  have hg : 0 ≤ r.gain i := hγ.le.trans (h.gain_floor i hi)
  have hpaid := payment_rank (by linarith : 0 < Li) hC hg hlocal
  have hp : Li^(2+3*(ε/20)) ≤ L^(2+ε/2) :=
    (Real.rpow_le_rpow (by linarith) hbig (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 2*C)) hg
  linarith

/-- Every prefix rank-times-deficit parameter has a polynomial cap, before
using the per-step radius inequality. -/
theorem prefix_argument {n : ℕ} (r : R3.Iteration.Run n) {L C γ ε logN : ℝ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (h : LocalBounds r L C γ ε logN) (i : ℕ) (hi : i ≤ n) :
    r.rank i*L ≤ (3*C)*L^(4+ε/2) := by
  have hl : 0 < L := by linarith
  have hp : 0 ≤ 2*C*L^(2+ε/2) := by positivity
  have hr := R3.Iteration.prefix_rank_le r hp
    (fun j hj => hγ.le.trans (h.gain_floor j hj)) (uniform_rank r hL hC hγ hε h) hi
  have hr' : r.rank i ≤ C+(2*C*L^(2+ε/2))*L :=
    hr.trans (add_le_add h.initial_rank (mul_le_mul_of_nonneg_left h.initial_defect hp))
  have hpow : L^(2+ε/2)*L*L = L^(4+ε/2) := by
    rw [show (4+ε/2) = (2+ε/2)+1+1 by ring, Real.rpow_add hl ((2+ε/2)+1) 1,
      Real.rpow_add hl (2+ε/2) 1, Real.rpow_one]
  have hbig : L ≤ L^(4+ε/2) := by
    calc
      L = L^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    _ ≤ (C+(2*C*L^(2+ε/2))*L)*L := mul_le_mul_of_nonneg_right hr' hl.le
    _ = C*L + 2*C*L^(4+ε/2) := by linear_combination 2*C*hpow
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hbig hC]


private noncomputable def widthFactor (C ε : ℝ) : ℝ :=
  (Real.log (2+3*C) + (4+ε/2)/((ε/2)/2))^2

/-- One coefficient handles both rank and radius after absorbing the
log-squared loss. It depends on the fixed parameters and not on L or N. -/
noncomputable def runConstant (C γ ε : ℝ) : ℝ := 2*C + (C/γ)*widthFactor C ε

theorem runConstant_ge {C γ ε : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    2*C ≤ runConstant C γ ε :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg hC hγ.le) (sq_nonneg _))

/-- All scalar rank and radius hypotheses of the earlier arithmetic run
follow from local paid-window witnesses and the actual per-step chart loss. -/
theorem arithmeticBounds_of_localBounds {n : ℕ} (r : R3.Iteration.Run n) {L C γ ε logN : ℝ}
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hγ : 0 < γ) (hε : 0 < ε)
    (h : LocalBounds r L C γ ε logN) :
    R3.Iteration.ArithmeticBounds r L (runConstant C γ ε) γ ε logN := by
  have c0 : 0 ≤ C := by linarith
  have b0 := runConstant_ge (ε := ε) c0 hγ
  have b1 : C ≤ runConstant C γ ε := by linarith
  constructor
  · exact h.initial_defect
  · exact h.initial_rank.trans b1
  · exact h.initial_width.trans b1
  · exact h.gain_floor
  · intro i hi
    apply (uniform_rank r hL c0 hγ hε.le h i hi).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right b0 (Real.rpow_nonneg (by linarith) _))
      (hγ.le.trans (h.gain_floor i hi))) _
  · intro i hi
    have hr := prefix_argument r hL c0 hγ hε.le h i hi.le
    have hArg : 1 ≤ 2+r.rank i*L := by
      nlinarith [mul_nonneg (h.rank_nonneg i hi.le) (show 0 ≤ L by linarith)]
    have hcmp := Real.log_le_log (by linarith : 0 < 2+r.rank i*L) (add_le_add_right hr 2)
    have hsize : (Real.log (2+r.rank i*L))^2 ≤ widthFactor C ε * L^(ε/2) :=
      (pow_le_pow_left₀ (Real.log_nonneg hArg) hcmp 2).trans
        (R3.Iteration.log_window_sq_le hL (by linarith) (by linarith) (by linarith))
    have hcoeff : C*widthFactor C ε ≤ runConstant C γ ε * γ := by
      unfold runConstant
      have hcancel : C/γ*widthFactor C ε*γ = C*widthFactor C ε := by field_simp
      nlinarith [mul_nonneg c0 hγ.le]
    calc
      _ ≤ _ := h.radius_step i hi
      _ ≤ r.logRadius i + C*(widthFactor C ε * L^(ε/2)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsize c0) _
      _ ≤ _ := by
        rw [← mul_assoc]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (by linarith) _)) _
  · exact h.terminal_width
  · exact h.terminal_count.trans (add_le_add (mul_le_mul_of_nonneg_right b1 (by linarith))
      (mul_le_mul_of_nonneg_right b1 (mul_nonneg (h.rank_nonneg n le_rfl) h.terminal_width)))

/-- Remaining number-theoretic existence input, using local moderate/rich
windows and the logarithmic radius rule on the actual Roth-number deficit. -/
def PromotionRuns : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∃ γ : ℝ, 0 < γ ∧
    ∀ᶠ N : ℕ in Filter.atTop, ∃ n : ℕ, ∃ r : R3.Iteration.Run n,
      LocalBounds r (2 + R3.deficit N) C γ ε (Real.log N)

theorem arithmeticRuns_of_promotionRuns (h : PromotionRuns) : R3.Iteration.ArithmeticRuns := by
  intro ε hε
  obtain ⟨C,hC,γ,hγ,hr⟩ := h ε hε
  have h0 := runConstant_ge (ε := ε) (by linarith : 0 ≤ C) hγ
  refine ⟨runConstant C γ ε, by linarith, γ, hγ, ?_⟩
  filter_upwards [hr, Filter.eventually_ge_atTop 1] with N hN hpos
  obtain ⟨n,r,hlocal⟩ := hN
  exact ⟨n, r, arithmeticBounds_of_localBounds r (by linarith [R3.deficit_nonneg (n := N) hpos])
    hC hγ hε hlocal⟩

/-- Conditional fixed-exponent upper bound, leaving the local arithmetic
window construction and terminal count explicitly in PromotionRuns. -/
theorem quarter_bound_of_promotionRuns (h : PromotionRuns) (s : ℝ) (hs : s < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (rothNumberNat N : ℝ) ≤ N * Real.exp (-c * (Real.log N)^s) :=
  R3.Iteration.quarter_bound_of_arithmeticRuns (arithmeticRuns_of_promotionRuns h) s hs


/-- A summable budget for levels j=0,1,..., with its finite remainder. -/
theorem harmonic_budget (n : ℕ) :
    (∑ j ∈ range n, (1:ℝ)/((j:ℝ)+1)^2) ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have hdiff : (2-2/((n:ℝ)+1))+1/((n:ℝ)+1)^2 ≤ 2-2/((n:ℝ)+1+1) := by
      have h1 : 0 < (n:ℝ)+1 := by positivity
      have h2 : 0 < (n:ℝ)+1+1 := by positivity
      field_simp
      nlinarith
    linarith

/-- A positive fraction of the moment spread over finitely many height bins
produces one bin with the uniform inverse-square lower bound. -/
theorem inverse_square_bin {n : ℕ} (hn : 0 < n) (mass : ℕ → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (ht : θ ≤ ∑ j ∈ range n, mass j) :
    ∃ j < n, θ / (2*((j:ℝ)+1)^2) ≤ mass j := by
  have hb := harmonic_budget n
  have h : θ/2*(∑ j ∈ range n, (1:ℝ)/((j:ℝ)+1)^2) ≤ θ := by
    nlinarith [mul_le_mul_of_nonneg_left hb hθ, div_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (show 0 ≤ (n:ℝ)+1 by positivity),
      mul_nonneg hθ (div_nonneg (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ (n:ℝ)+1 by positivity))]
  obtain ⟨j,hj,hm⟩ := select_bin (range n) (show (range n).Nonempty from ⟨0, mem_range.mpr hn⟩) mass
    (fun j => (1:ℝ)/((j:ℝ)+1)^2) (θ/2) (h.trans ht)
  refine ⟨j, mem_range.mp hj, ?_⟩
  convert hm using 1
  field_simp

/-- Exact logarithmic bounds for a selected bin T of a normalized density.
The retained moment fraction θ/(1+j)² gives the stated logarithmic error. -/
theorem bin_log_bounds {X : Type*} [Fintype X] (T : Finset X) (hT : T.Nonempty)
    (h : X → ℝ) {W θ j t a : ℝ} (hW : 0 < W) (hθ : 0 < θ) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (h0 : ∀ x, 0 ≤ h x) (norm : ∑ x, h x = W)
    (lo : ∀ x ∈ T, Real.exp j ≤ h x) (hi : ∀ x ∈ T, h x ≤ Real.exp (j+1))
    (moment : W * θ * Real.exp ((t-1)*a) / (1+j)^2 ≤ ∑ x ∈ T, (h x)^t) :
    j ≤ Real.log (W / T.card) ∧
    Real.log (W / T.card) ≤ t*(j+1) - (t-1)*a + 2*Real.log (1+j) - Real.log θ := by
  have htc : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hj1 : 0 < 1+j := by linarith
  have hsub : ∑ x ∈ T, h x ≤ W := by
    rw [← norm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => h0 x)
  have hmin := (sum_le_sum lo).trans hsub
  simp only [sum_const, nsmul_eq_mul] at hmin
  have hmax : ∑ x ∈ T, (h x)^t ≤ T.card * Real.exp (t*(j+1)) := by
    calc
      _ ≤ ∑ _x ∈ T, (Real.exp (j+1))^t :=
        sum_le_sum (fun x hx => Real.rpow_le_rpow (h0 x) (hi x hx) ht)
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← Real.exp_mul, mul_comm (j+1)]
  have hlow := Real.log_le_log (by positivity) hmin
  rw [Real.log_mul htc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlow
  have hhigh := Real.log_le_log (by positivity) (moment.trans hmax)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hW.ne' hθ.ne', Real.log_pow, Real.log_exp,
    Real.log_mul htc.ne' (Real.exp_pos _).ne', Real.log_exp] at hhigh
  norm_num only [Nat.cast_ofNat] at hhigh
  rw [Real.log_div hW.ne' htc.ne']
  constructor <;> linarith

end R3.PromotionSchedule
