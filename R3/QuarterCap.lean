import R3.PhysicalResetLimit
import R3.UpperConditions
import R3.ResetOrderEnvelope

/-! Deterministic cap and minimum-bin controls across rejected trials. -/
open Filter
namespace R3.QuarterCap
noncomputable def budget (L δ : ℝ) (m : ℕ) := L*(L^(-δ))^m
noncomputable def count (δ : ℝ) : ℕ := ⌈1/δ⌉₊

theorem initial (L δ : ℝ) : budget L δ 0=L := by simp [budget]
theorem succ (L δ : ℝ) (m) : budget L δ (m+1)=budget L δ m*L^(-δ) := by simp [budget,pow_succ,mul_assoc]

theorem range {L δ : ℝ} (hL : 1≤L) (hδ : 0≤δ) (m : ℕ) : 0≤budget L δ m ∧ budget L δ m≤L := by
  have lp : 0≤L := zero_le_one.trans hL
  have pos : 0≤L^(-δ) := Real.rpow_nonneg lp _
  have one : L^(-δ)≤1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL (neg_nonpos.mpr hδ)
  exact ⟨mul_nonneg lp (pow_nonneg pos _),mul_le_of_le_one_right lp (pow_le_one₀ pos one)⟩

theorem last {L δ : ℝ} (hL : 1≤L) (hδ : 0<δ) : budget L δ (count δ) ≤1 := by
  have lp := zero_lt_one.trans_le hL
  have threshold : 1≤(count δ:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (1/δ))
  have eq : budget L δ (count δ) = L^(1+(-δ)*(count δ:ℝ)) := by
    unfold budget
    rw [←Real.rpow_mul_natCast lp.le,Real.rpow_add lp,Real.rpow_one]
  rw [eq]
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL
    (by linarith only [threshold] : 1+(-δ)*(count δ:ℝ)≤0)

theorem large_bins {B c δ a₀ γ θ : ℝ} (hB : 2≤B) (hc : 0<c) (hδ : 0<δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (t j d : ℝ), 1≤t → t≤B → c/16≤d →
      PhysicalUpperDescent.cutoff t δ L-1<j →
      1<j ∧ 4*(Real.log 32+|Real.log θ|+γ)≤d*j ∧ a₀≤d*j/2 := by
  let M := max 2 (max (16*(4*(Real.log 32+|Real.log θ|+γ))/c) (32*a₀/c))
  have bp := (by linarith : 0<B)
  filter_upwards [eventually_ge_atTop (1:ℝ),ColdOrderChange.high_bins_eventually B δ M bp hδ]
    with L hL high
  intro t j d t1 tB dlow bin
  have hg : PhysicalUpperDescent.cutoff B δ L ≤ PhysicalUpperDescent.cutoff t δ L := by
    unfold PhysicalUpperDescent.cutoff
    exact div_le_div_of_nonneg_left (mul_nonneg hδ.le (Real.log_nonneg hL)) (by positivity) (by linarith)
  have m := high j ((sub_le_sub_right hg 1).trans_lt bin)
  have j2 : 2≤j := (le_max_left ..).trans m
  have cp := mul_le_mul_of_nonneg_right dlow (by linarith only [j2] : 0≤j)
  have lo := (div_le_iff₀ hc).mp ((le_max_left ..).trans ((le_max_right ..).trans m))
  have a := (div_le_iff₀ hc).mp ((le_max_right ..).trans ((le_max_right ..).trans m))
  exact ⟨by linarith only [j2],by linarith only [lo,cp],by linarith only [a,cp]⟩
end R3.QuarterCap
