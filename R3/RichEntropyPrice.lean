import R3.ActualRichSampler
import R3.RichDyadicPrice
import R3.RichRankCharge

/-! Exact entropy prices of the selected rich experiment, including its
moment discount. A rich bin of any normalized source has nonnegative
rounded rich energy. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichOrders
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Mass one puts the inverse density of a height-j bin above j. -/
theorem height_deficit (T : Finset G) (f : G→ℝ) {W j : ℝ} (hw : 0<W) (ht : T.Nonempty)
    (hf : ∀ z,0≤f z) (mf : mass f=1) (bin : ∀ z∈T, Real.exp j ≤ W*f z) :
    j ≤ Real.log (W/(T.card:ℝ)) := by
  have ct : 0 < (T.card:ℝ) := by exact_mod_cast ht.card_pos
  have total : (∑ z ∈ T, f z) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hf z)).trans_eq mf
  have p := sum_le_sum (s := T) bin
  rw [sum_const,nsmul_eq_mul,←mul_sum] at p
  have h : Real.exp j ≤ W/(T.card:ℝ) :=
    (le_div_iff₀ ct).mpr (by linarith [mul_le_mul_of_nonneg_left total hw.le])
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

variable {n : ℕ} [NeZero n]

theorem exact_budgets (T N D : Finset (ZMod n)) (B : ZMod n→ℝ) (k : ℕ) {W U C : ℝ}
    (hk : 1≤k) (hw : 0<W) (hu : 0<U) (ht : T.Nonempty) (hn : N.Nonempty) (hD : D.Nonempty)
    (hb : ∀ z,0≤B z) (mb : mass B=1) (hc : 0<C) (volume : ((T+D).card:ℝ) ≤ C*W) :
    let b := Real.log (W/(T.card:ℝ))
    let A := MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)
    let Z := partition k T B
    sourceBudget T D Z ≤ 1+Real.log C+Real.log 16+((k:ℝ)+1)*b-(k:ℝ)*A ∧
    receiverBudget T N k U Z = 1+2*Real.log 16+(k:ℝ)*b+
      ((k:ℝ)+1)*Real.log ((N.card:ℝ)*U)-(k:ℝ)*A := by
  let Z := partition k T B
  let A := MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)
  let M := Z*W^k/(T.card:ℝ)^(k+1)
  have mt : 0<(T.card:ℝ) := by exact_mod_cast ht.card_pos
  have mn : 0<(N.card:ℝ) := by exact_mod_cast hn.card_pos
  have md : 0<((T+D).card:ℝ) := by exact_mod_cast (ht.add hD).card_pos
  have kz : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have zp : 0<Z := partition_pos k T B ht hb mb
  obtain ⟨inner,outer⟩ := selected_cost_logs k mt hw zp mn hu (show M=_ from rfl)
  have ae : A=Real.log M/(k:ℝ) := integer_energy k T B hw
  have lg : Real.log M=(k:ℝ)*A := by rw [ae]; field_simp
  rw [lg] at inner outer
  constructor
  · have vol := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left volume (by norm_num : 0≤(16:ℝ))) zp.le
    have cost : Real.log (16*((T+D).card:ℝ)/Z) ≤ Real.log (C*(16*W/Z)) := by
      apply Real.log_le_log (div_pos (mul_pos (by norm_num) md) zp)
      convert vol using 1 <;> ring
    rw [Real.log_mul hc.ne' (div_pos (mul_pos (by norm_num) hw) zp).ne',inner] at cost
    dsimp only [sourceBudget]
    linarith
  · dsimp only [receiverBudget]
    let w := (T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z
    change Real.log (16*w)=_ at outer
    change 1+Real.log (256*w)=_
    have wp : 0<w := div_pos (mul_pos mt (mul_pos (pow_pos mn _) (pow_pos hu _))) zp
    rw [show (256:ℝ)*w=16*(16*w) by ring,Real.log_mul (by norm_num) (mul_pos (by norm_num) wp).ne',outer]
    ring

/-- For a bounded integer order, both entropy factors of the adaptive
sampler are bounded at the scales in the rich rank estimate. -/
theorem upper_budgets (T N D : Finset (ZMod n)) (B : ZMod n→ℝ) (k : ℕ) {W U C c r Pa : ℝ}
    (hk : 1≤k) (hw : 0<W) (hu : 0<U) (ht : T.Nonempty) (hn : N.Nonempty) (hD : D.Nonempty)
    (hb : ∀ z,0≤B z) (mb : mass B=1) (hc : 0<C) (volume : ((T+D).card:ℝ)≤C*W)
    (c0 : 0≤c) (cf : Real.log C≤c) (kr : (k:ℝ)+1≤r)
    (outer : Real.log ((N.card:ℝ)*U)≤Pa) (pa0 : 0≤Pa)
    (bp : 0 ≤ Real.log (W/(T.card:ℝ)))
    (ap : 0 ≤ MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)) :
    let b := Real.log (W/(T.card:ℝ))
    let H := 32+c+r
    let Z := partition k T B
    sourceBudget T D Z ≤ H*(1+b) ∧ receiverBudget T N k U Z ≤ H*(1+b+Pa) := by
  obtain ⟨Q,P⟩ := exact_budgets T N D B k hk hw hu ht hn hD hb mb hc volume
  let b := Real.log (W/(T.card:ℝ))
  let A := MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)
  change _ ≤ 1+Real.log C+Real.log 16+((k:ℝ)+1)*b-(k:ℝ)*A at Q
  change _ = 1+2*Real.log 16+(k:ℝ)*b+((k:ℝ)+1)*Real.log ((N.card:ℝ)*U)-(k:ℝ)*A at P
  have log16 := Real.log_le_sub_one_of_pos (by norm_num : 0<(16:ℝ))
  have k0 : (0:ℝ)≤k := Nat.cast_nonneg _
  have r0 : 0≤r := by linarith
  have ad := mul_nonneg k0 ap
  have dc := mul_le_mul_of_nonneg_right kr bp
  have dy := (mul_le_mul_of_nonneg_left outer (by positivity : 0≤(k:ℝ)+1)).trans
    (mul_le_mul_of_nonneg_right kr pa0)
  dsimp only
  constructor
  · nlinarith [mul_nonneg c0 bp]
  · nlinarith [mul_nonneg c0 bp,mul_nonneg c0 pa0]

end R3.UniformRichLens
