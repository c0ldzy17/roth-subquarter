import R3.SparsePositiveSeed

/-! An explicit quadratic local deficit budget for the first-sift companion.
The two density inputs allow a factor of two for preliminary window losses. -/

namespace R3.SparseSeedBudget
open Finset R3.SparsePositiveSeed
variable {G : Type*}

theorem halfOrder_bound {P T : Finset G} (hT : T.Nonempty) {α : ℝ} (ha : 0<α) (ha1 : α≤1)
    (ht : (P.card:ℝ)≤(2/α)*(T.card:ℝ)) :
    (localHalfOrder P T:ℝ) ≤ 6+2*Real.log (1/α) := by
  let b := P.card/T.card+1
  let c := Nat.clog 2 b
  have tp : 0<(T.card:ℝ) := Nat.cast_pos.mpr hT.card_pos
  have al : 0≤Real.log (1/α) := Real.log_nonneg ((one_le_div ha).mpr ha1)
  have d : ((P.card/T.card:ℕ):ℝ) ≤ 2/α := by
    apply (mul_le_mul_iff_of_pos_right tp).mp
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self P.card T.card) ht
  have hb : (b:ℝ) ≤ 3/α := by
    change ((P.card/T.card+1:ℕ):ℝ) ≤ _
    rw [Nat.cast_add,Nat.cast_one]
    have u : 1≤1/α := (one_le_div ha).mpr ha1
    rw [div_eq_mul_inv] at d u ⊢
    linarith
  change ((c+1:ℕ):ℝ)≤_
  rw [Nat.cast_add,Nat.cast_one]
  by_cases hzero : c=0
  · simp only [hzero,Nat.cast_zero,zero_add]
    linarith
  have raw : 2^(c-1)<b := Nat.pow_lt_of_lt_clog (by change c-1<c; omega)
  have hr : (2:ℝ)^(c-1)≤(b:ℝ) := by exact_mod_cast raw.le
  have lr := Real.log_le_log (by positivity) (hr.trans hb)
  rw [Real.log_pow,Real.log_div (by norm_num) ha.ne'] at lr
  have hl2 : (1/2:ℝ)≤Real.log 2 := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : 0<(1/2:ℝ))
    rw [one_div,Real.log_inv] at hl
    linarith
  have upper := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have lower := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α:=ℝ) (c-1))
  have eq : (c:ℝ)=((c-1:ℕ):ℝ)+1 := by exact_mod_cast (show c=(c-1)+1 by omega)
  rw [one_div,Real.log_inv]
  linarith

theorem log_companion {P T : Finset G} (hT : T.Nonempty)
    {α W a c i : ℝ} (ha : 0<α) (ha1 : α≤1) (hW : 0<W)
    (hsource : (α/2)*W≤a) (hc : 0<c) (ht : (P.card:ℝ)≤(2/α)*(T.card:ℝ))
    (size : c*(a/W)^(16*localHalfOrder P T+1+1)/32 ≤ i) :
    Real.log (c/i) ≤ 128*(2+Real.log (1/α))^2 := by
  let L := 2+Real.log (1/α)
  let m := localHalfOrder P T
  let p := 16*m+1+1
  let β := α/2
  have hβ : 0<β := by dsimp [β]; positivity
  have hl : 0≤Real.log (1/α) := Real.log_nonneg ((one_le_div ha).mpr ha1)
  have hL : 2≤L := by dsimp [L]; linarith
  have hm : (m:ℝ)≤6+2*Real.log (1/α) := halfOrder_bound hT ha ha1 ht
  have hp : (p:ℝ)≤64*L := by
    dsimp only [p]
    push_cast
    dsimp [L]
    linarith
  have hβl : Real.log (1/β)≤L := by
    have eq : 1/β=2*(1/α) := by dsimp [β]; ring
    rw [eq,Real.log_mul (by norm_num) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [L]
    linarith
  have hden : β≤a/W := (le_div_iff₀ hW).mpr hsource
  have power := pow_le_pow_left₀ hβ.le hden p
  have hs : c*β^p≤32*i := by
    change c*(a/W)^p/32 ≤ i at size
    linarith [mul_le_mul_of_nonneg_left power hc.le]
  have hpos := mul_pos hc (pow_pos hβ p)
  have hi : 0 < i := by linarith
  have logh := Real.log_le_log hpos hs
  rw [Real.log_mul hc.ne' (pow_pos hβ p).ne',Real.log_pow,Real.log_mul (by norm_num) hi.ne'] at logh
  have hraw : Real.log (c/i)≤Real.log 32+(p:ℝ)*Real.log (1/β) := by
    rw [Real.log_div hc.ne' hi.ne',one_div,Real.log_inv]
    linarith
  have hmul := (mul_le_mul_of_nonneg_left hβl (Nat.cast_nonneg (α:=ℝ) p)).trans
    (mul_le_mul_of_nonneg_right hp (show 0≤L by linarith))
  have h32 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  change Real.log (c/i)≤128*L^2
  nlinarith only [hraw,hmul,h32,hL,sq_nonneg (L-2)]

end R3.SparseSeedBudget
