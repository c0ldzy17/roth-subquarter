import R3.RichSamplerBudgets
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The actual number of adaptive dyadic scales grows logarithmically in
the rich bin's energy gap. Its total smoothing horizon grows linearly. -/
namespace R3.UniformRichLens

private theorem round_two (K : ℕ) (hk : 0<K) : 2^(Nat.clog 2 K) ≤ 2*K := by
  cases h : Nat.clog 2 K with
  | zero => simp; omega
  | succ m =>
    have ml : m < Nat.clog 2 K := by omega
    have hp := Nat.pow_lt_of_lt_clog ml
    rw [pow_succ]
    omega

theorem dyadic_price (v : ℝ) :
    ((2^batches v : ℕ):ℝ) ≤ 32*(1+max 0 v) ∧
    ((batches v:ℝ)+1) ≤ 14*Real.log (2+max 0 v) := by
  let s := max 0 v
  have sn : 0≤s := le_max_left _ _
  have ks := WeightedWindow.cutoff_spec (A := 6*Real.exp s) (by norm_num : 0<(1/32:ℝ))
    (by norm_num : (1/32:ℝ)≤1)
  have pos : 0<limitK v := ks.1
  have ksize := ks.2.1
  have ma : max 1 (6*Real.exp s) = 6*Real.exp s :=
    max_eq_right (by linarith [Real.one_le_exp sn])
  have harg : (64:ℝ)*(6*Real.exp s)/(1/32) = 12288*Real.exp s := by ring
  rw [ma,harg,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at ksize
  have l1 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have l2 : 0 < Real.log 2 := by linarith
  have lK : Real.log 12288 ≤ 14*Real.log 2 := by
    have d := Real.log_le_log (by norm_num : 0<(12288:ℝ)) (by norm_num : (12288:ℝ)≤2^14)
    simpa only [Real.log_pow,Nat.cast_ofNat] using d
  have ks' : (limitK v:ℝ) ≤ 16*(1+s) := by
    change (limitK v:ℝ) < 1+(Real.log 12288+s)/Real.log 2 at ksize
    have km := (lt_div_iff₀ l2).1 (show (limitK v:ℝ)-1 < (Real.log 12288+s)/Real.log 2 by linarith)
    have bnd : (15+16*s)*Real.log 2 ≥ 14*Real.log 2+s := by
      nlinarith [mul_nonneg sn (sub_nonneg.mpr l1)]
    apply (mul_le_mul_iff_left₀ l2).mp
    nlinarith only [km.le,lK,bnd]
  have p := round_two (limitK v) pos
  have pw : ((2^batches v:ℕ):ℝ) ≤ 32*(1+s) := by
    have p' : ((2^batches v:ℕ):ℝ) ≤ 2*(limitK v:ℝ) := by exact_mod_cast p
    linarith
  refine ⟨pw,?_⟩
  have logpow := Real.log_le_log (by positivity : 0<((2^batches v:ℕ):ℝ)) pw
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
    Real.log_mul (by norm_num) (by linarith : 1+s ≠ 0)] at logpow
  have l32 : Real.log 32 = 5*Real.log 2 := by
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]
    norm_num
  rw [l32] at logpow
  have lmax := Real.log_le_log (by linarith : 0<1+s) (by linarith : 1+s≤2+s)
  have lfloor := Real.log_le_log (by norm_num : 0<(2:ℝ)) (by linarith : 2≤2+s)
  change (batches v:ℝ)+1 ≤ 14*Real.log (2+s)
  have A : ((batches v:ℝ)-5)*Real.log 2 ≤ Real.log (2+s) := by linarith
  by_cases small : (batches v:ℝ) ≤ 5
  · linarith
  · nlinarith [mul_nonneg (show 0≤(batches v:ℝ)-5 by linarith) (sub_nonneg.mpr l1)]

end R3.UniformRichLens
