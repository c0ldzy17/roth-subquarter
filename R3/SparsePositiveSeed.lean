import R3.SparseSignedSeed
import R3.LocalSiftTable

/-! The odd output order keeps the power increasing on the entire real line.
Only the upper comparison between the signed and raw correlations is needed
on the difference support of the auxiliary chart. -/

open scoped BigOperators
open Finset R3.Unbalancing R3.MidpointSeed R3.LocalizedMidpoint R3.FirstCompanionExtract
open R3.LocalSiftTable

namespace R3.SparsePositiveSeed
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem centered_upper {A E : Finset G} (ha : A.Nonempty) (he : E.Nonempty) (d : G)
    (hminus : ∀ x∈A,x-d∈E) (hplus : ∀ x∈A,x+d∈E) :
    1+autocorr (localBalanced A E) d ≤ signal E.card A d := by
  let a := (A.card:ℝ)
  let e := (E.card:ℝ)
  let α := a/e
  let c := Real.sqrt e/a
  have hA : 0<a := Nat.cast_pos.mpr ha.card_pos
  have hE : 0<e := Nat.cast_pos.mpr he.card_pos
  have cross : (∑ x,ind A x*ind E (x-d)) = a := by
    change _=(A.card:ℝ)
    rw [←mass_ind A]
    apply sum_congr rfl
    intro x _
    by_cases hx : x∈A <;> simp [ind,hx,hminus]
  have swap : (∑ x,ind E x*ind A (x-d))=a := by
    have shift := Equiv.sum_comp (Equiv.addRight d) (fun x => ind E x*ind A (x-d))
    calc
      _ = ∑ x,ind E (x+d)*ind A x := by simpa using shift.symm
      _ = a := by
        change _=(A.card:ℝ)
        rw [←mass_ind A]
        apply sum_congr rfl
        intro x _
        by_cases hx : x∈A <;> simp [ind,hx,hplus]
  have overlap : autocorr (ind E) d ≤ e := by
    change _≤(E.card:ℝ)
    rw [←mass_ind E]
    apply sum_le_sum
    intro x _
    by_cases hx : x∈E <;> by_cases hd : x-d∈E <;> simp [ind,hx,hd]
  have expand : autocorr (localBalanced A E) d =
      c^2*(autocorr (ind A) d-α*(∑ x,ind A x*ind E (x-d))-
        α*(∑ x,ind E x*ind A (x-d))+α^2*autocorr (ind E) d) := by
    simp only [autocorr,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro x _
    change (c*(ind A x-α*ind E x))*(c*(ind A (x-d)-α*ind E (x-d)))=_
    ring
  have eqc : 1+c^2*(autocorr (ind A) d-α*a-α*a+α^2*e)=signal E.card A d := by
    change _=e/a^2*autocorr (ind A) d
    dsimp [c,α]
    rw [div_pow,Real.sq_sqrt hE.le]
    field_simp
    ring
  rw [expand,cross,swap,←eqc]
  have bounded := mul_le_mul_of_nonneg_left overlap (sq_nonneg α)
  have bounded' := mul_le_mul_of_nonneg_left bounded (sq_nonneg c)
  linarith

private theorem choose_blocks (m : ℕ) : 120^m ≤ (16*m+1).choose (2*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,show 16*(m+1)+1=(16*m+1)+16 by omega,Nat.mul_succ 2 m,Nat.add_choose_eq]
    have h := Finset.single_le_sum (s := Finset.antidiagonal (2*m+2))
      (f := fun ij : ℕ × ℕ => (16*m+1).choose ij.1 * (16:ℕ).choose ij.2)
      (fun _ _ => Nat.zero_le _)
      (show (2*m,2) ∈ Finset.antidiagonal (2*m+2) from Finset.mem_antidiagonal.mpr rfl)
    exact (Nat.mul_le_mul_right 120 ih).trans (by simpa [Nat.choose] using h)

noncomputable def localHalfOrder (P T : Finset G) : ℕ := Nat.clog 2 (P.card/T.card+1)+1

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem localHalfOrder_spec {P T : Finset G} (hP : P.Nonempty) (hT : T.Nonempty) :
    (1/2:ℝ)^(2*localHalfOrder P T) ≤ (T.card:ℝ)/P.card := by
  let b := P.card/T.card+1
  have H : b ≤ 2^(Nat.clog 2 b) := Nat.le_pow_clog (by decide) b
  have hg : P.card < b*T.card := by
    dsimp [b]
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ P.card hT.card_pos
  have hm : Nat.clog 2 b ≤ 2*localHalfOrder P T := by
    change Nat.clog 2 b ≤ 2*(Nat.clog 2 b+1)
    omega
  have hpow : 2^(Nat.clog 2 b) ≤ 2^(2*localHalfOrder P T) :=
    Nat.pow_le_pow_right (by decide) hm
  have hn := hg.le.trans (Nat.mul_le_mul_right _ (H.trans hpow))
  have hn' : (P.card:ℝ) ≤ (2:ℝ)^(2*localHalfOrder P T)*T.card := by exact_mod_cast hn
  have hG : 0<(P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) hG]
  simpa [mul_comm] using hn'

theorem upper_on_difference {A E C : Finset G} (ha : A.Nonempty) (he : E.Nonempty)
    (fit : ∀ u∈C,∀ v∈C,∀ x∈A,x-(u-v)∈E ∧ x+(u-v)∈E) (d : G)
    (h : 0<autocorr (law C) d) : 1+autocorr (localBalanced A E) d ≤ signal E.card A d := by
  by_cases yes : ∃ u∈C, ∃ v∈C,u-v=d
  · obtain ⟨u,hu,v,hv,rfl⟩ := yes
    exact centered_upper ha he _ (fun x hx => (fit u hu v hv x hx).1)
      (fun x hx => (fit u hu v hv x hx).2)
  · exfalso
    have zero : autocorr (law C) d=0 := by
      apply sum_eq_zero
      intro u _
      by_cases hu : u∈C
      · have hv : u-d∉C := fun hv => yes ⟨u,hu,u-d,hv,by abel⟩
        rw [SparseSignedSeed.law_not_mem hv,mul_zero]
      · rw [SparseSignedSeed.law_not_mem hu,zero_mul]
    linarith

theorem positive_at {A E T C P : Finset G}
    (hA : A.Nonempty) (hE : E.Nonempty) (hf : ThreeAPFree (A : Set G))
    (hT : T⊆A) (hC : C.Nonempty) (hP : P.Nonempty) (large : 2*(E.card:ℝ)≤(A.card:ℝ)^2)
    (cover : ∀ a∈T,∀ x∈A,a+a-x∈E)
    (fit : ∀ a∈T,∀ u∈C,∀ v∈C,a+a-(u+v)∈P)
    (shifts : ∀ u∈C,∀ v∈C,∀ x∈A,x-(u-v)∈E ∧ x+(u-v)∈E)
    (m : ℕ) (hm : 0<m) (hd : (1/2:ℝ)^(2*m)≤(T.card:ℝ)/P.card) :
    (9/8:ℝ)^(16*m+1) ≤ ∑ d,autocorr (law C) d*(signal E.card A d)^(16*m+1) := by
  let f := localBalanced A E
  let w := autocorr (law C)
  have low := SparseSignedSeed.window_signed hA hE hf hT hC large cover fit m
  have pr : 0<(P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have base : (1/4:ℝ)^(2*m) ≤ ∑ d,w d*(autocorr f d)^(2*m) := by
    apply (mul_le_mul_iff_of_pos_left pr).mp
    have hh := (le_div_iff₀ pr).mp hd
    have mult := mul_le_mul_of_nonneg_right hh (show 0≤(1/2:ℝ)^(2*m) by positivity)
    have id : (1/4:ℝ)^(2*m)=(1/2:ℝ)^(2*m)*(1/2:ℝ)^(2*m) := by rw [←mul_pow]; norm_num
    rw [id]
    apply le_trans _ low
    simpa only [mul_comm,mul_assoc,mul_left_comm] using mult
  have up := binomial_lower w (autocorr f) (autocorr_moment (law C) f)
    (show 2*m≤16*m+1 by omega)
  have block : (120:ℝ)^m ≤ ((16*m+1).choose (2*m):ℝ) := by exact_mod_cast choose_blocks m
  have odd : Odd (16*m+1) := ⟨8*m,by omega⟩
  calc
    _ ≤ (9/8:ℝ)^(17*m) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((9/8:ℝ)^17)^m := pow_mul _ _ _
    _ ≤ ((120:ℝ)*(1/4)^2)^m := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = (120:ℝ)^m*(1/4)^(2*m) := by rw [mul_pow,pow_mul]
    _ ≤ _ := mul_le_mul block base (by positivity) (by positivity)
    _ ≤ _ := up
    _ ≤ _ := by
      apply sum_le_sum
      intro d _
      by_cases hz : w d=0
      · change w d*_≤w d*_
        simp [hz]
      · have hpos := lt_of_le_of_ne (weight_nonneg C d) (Ne.symm hz)
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg C d)
        exact odd.pow_le_pow.mpr (upper_on_difference hA hE shifts d hpos)

end R3.SparsePositiveSeed
