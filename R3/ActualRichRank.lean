import R3.RichEntropyPrice

/-! Convert the computed rank of the actual local rich sampler to a
uniform fixed-slack rank budget. Constants depend on the maximal rounded
order and the geometric and entropy coefficients. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichOrders
open PhysicalChart (Frame)
open AdaptiveWindowTransfer (fee batch)

private theorem bounded_fee (d : ℕ) {P Q P' Q' : ℝ}
    (pp : P≤P') (qq : Q≤Q') (p0 : 0≤P') (q0 : 0≤Q') :
    (fee d P Q (1/32):ℝ) ≤ 16*(((d:ℝ)+1)*(2+9216*P')*Q'+Real.log 4)+1 := by
  have bm : batch P (1/32) ≤ batch P' (1/32) := by
    apply Nat.add_le_add_right
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pp (by norm_num)) (by norm_num)
  have dd : 0 ≤ (d:ℝ)+1 := by positivity
  have hp : ((d:ℝ)+1)*(batch P (1/32):ℝ)*Q ≤ ((d:ℝ)+1)*(batch P' (1/32):ℝ)*Q' :=
    (mul_le_mul_of_nonneg_left qq (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast bm) dd) q0)
  have fm : fee d P Q (1/32) ≤ fee d P' Q' (1/32) := by
    apply Nat.ceil_mono
    linarith
  apply le_trans (show (fee d P Q (1/32):ℝ) ≤ (fee d P' Q' (1/32):ℝ) by exact_mod_cast fm)
  have l := AdaptiveWindowTransfer.fee_le d p0 q0 (by norm_num : 0<(1/32:ℝ))
  convert l using 1 <;> ring

noncomputable def rankConst (c r : ℝ) := 2200000*(32+c+r)^2

theorem raw_rich_fee {d : ℕ} {P Q b Pa c r : ℝ}
    (b0 : 0≤b) (p0 : 0≤Pa) (c0 : 0≤c) (r0 : 0≤r)
    (upperD : (d:ℝ)+1 ≤ 14*Real.log (2+r*(1+b)))
    (upperQ : Q ≤ (32+c+r)*(1+b)) (upperP : P ≤ (32+c+r)*(1+b+Pa)) :
    (fee d P Q (1/32):ℝ) ≤ rankConst c r*(1+b)*(1+b+Pa)*Real.log (2+r*(1+b)) := by
  let H := 32+c+r
  let X := H*(1+b)
  let Y := H*(1+b+Pa)
  let l := Real.log (2+r*(1+b))
  have h1 : 1≤H := by dsimp [H]; linarith
  have x1 : 1≤X := by
    dsimp [X]; nlinarith [mul_nonneg (show 0≤H by linarith) b0]
  have y1 : 1≤Y := by
    dsimp [Y]; nlinarith [mul_nonneg (show 0≤H by linarith) (add_nonneg b0 p0)]
  have hl : 1/2≤l := by
    have hz := Real.log_le_log (by norm_num : 0<(2:ℝ))
      (by nlinarith [mul_nonneg r0 (show 0≤1+b by linarith)] : 2≤2+r*(1+b))
    dsimp [l]; linarith [Real.log_two_gt_d9]
  have charge := bounded_fee d upperP upperQ (show 0≤Y by linarith) (show 0≤X by linarith)
  change _ ≤ 16*(((d:ℝ)+1)*(2+9216*Y)*X+Real.log 4)+1 at charge
  have f1 : 2+9216*Y ≤ 9218*Y := by linarith
  have f2 := mul_le_mul upperD f1 (show 0≤2+9216*Y by linarith) (show 0≤14*l by linarith)
  have f3 := mul_le_mul_of_nonneg_right f2 (show 0≤X by linarith)
  change ((d:ℝ)+1)*(2+9216*Y)*X ≤ 14*l*(9218*Y)*X at f3
  have prod : 1≤X*Y := one_le_mul_of_one_le_of_one_le x1 y1
  have half : 1/2 ≤ X*Y*l := by nlinarith [mul_nonneg (sub_nonneg.mpr prod) (show 0≤l by linarith)]
  have log4 := Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
  have res : (fee d P Q (1/32):ℝ) ≤ 2200000*(X*Y*l) := by nlinarith only [charge,f3,half,log4]
  convert res using 1
  dsimp [X,Y,H,l,rankConst]
  ring

variable {n : ℕ} [NeZero n]

theorem physical_rank_fee (C : Frame n) (T N : Finset (ZMod n)) (B : ZMod n→ℝ)
    (k : ℕ) {W U D c r Pa L j cap P a s m δ : ℝ}
    (hk : 1≤k) (hw : 0<W) (hu : 0<U) (ht : T.Nonempty) (hn : N.Nonempty)
    (hb : ∀ z,0≤B z) (mb : mass B=1) (hD : 0<D)
    (volume : ((T+RichAnchor.buffer C).card:ℝ)≤D*W)
    (c0 : 0≤c) (cf : Real.log D≤c) (kr : (k:ℝ)+1≤r)
    (outer : Real.log ((N.card:ℝ)*U)≤Pa) (pa0 : 0≤Pa)
    (bp : 0 ≤ Real.log (W/(T.card:ℝ)))
    (ap : 0 ≤ MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B))
    (L1 : 1≤L) (j1 : 1≤j) (jcap : j≤cap) (jP : j≤P)
    (capL : cap≤m*L) (a0 : 0≤a) (s0 : 0≤s) (m0 : 0≤m) (δ0 : 0<δ)
    (bin : Real.log (W/(T.card:ℝ)) ≤ a*j) (entropy : Pa≤s*P*cap/j) :
    (physicalFee C T N B k W U:ℝ) ≤
      RichPhysical.rankCoefficient (rankConst c r) a s r m δ * P * L^δ * cap := by
  let b := Real.log (W/(T.card:ℝ))
  let A := MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)
  have hmax : max 0 (gap T B k W) ≤ r*(1+b) := by
    have k0 : 0≤(k:ℝ) := Nat.cast_nonneg _
    have r0 : 0≤r := by linarith
    apply max_le (mul_nonneg r0 (by dsimp [b]; linarith))
    change ((k:ℝ)+1)*(b-A) ≤ _
    have up := mul_le_mul_of_nonneg_left (show b-A≤1+b by dsimp [A]; linarith)
      (by positivity : 0≤(k:ℝ)+1)
    exact up.trans (mul_le_mul_of_nonneg_right kr (by dsimp [b]; linarith))
  have scale := (dyadic_price (gap T B k W)).2.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity : 0<2+max 0 (gap T B k W)) (add_le_add_right hmax 2)) (by norm_num : 0≤(14:ℝ)))
  obtain ⟨qi,pi⟩ := upper_budgets T N (RichAnchor.buffer C) B k hk hw hu ht hn
    ⟨0,Bohr.zero_mem _ _⟩ hb mb hD volume c0 cf kr outer pa0 bp ap
  have r0 : 0≤r := by linarith [Nat.cast_nonneg k (α:=ℝ)]
  have raw := raw_rich_fee bp pa0 c0 r0 scale qi pi
  exact RichPhysical.entropy_rank_fee L1 j1 jcap jP capL bp pa0
    (show 0≤rankConst c r by dsimp [rankConst]; positivity) a0 s0 r0 m0 δ0 bin entropy raw

end R3.UniformRichLens
