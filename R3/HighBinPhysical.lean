import R3.SampleGeometryCost
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! Converting a pointwise convolution bin to a lower bound on a restricted
physical moment, with the probability-law cap charged only once. -/

open Finset
namespace R3.HighBinPhysical
open RichExtraction (conv mass)
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def average (W : ℝ) (ν : G→ℝ) (T : Finset G) (d : G) : ℝ :=
  W*(∑ t∈T,ν (t+d))/(T.card:ℝ)

theorem average_nonneg {W : ℝ} {ν : G→ℝ} (T : Finset G) (hw : 0≤W)
    (hn : ∀ x, 0≤ν x) (d : G) : 0≤average W ν T d := by
  exact div_nonneg (mul_nonneg hw (sum_nonneg (fun t _ => hn _))) (Nat.cast_nonneg _)

theorem bin_average {W j : ℝ} (ν a : G→ℝ) (T : Finset G) (ht : T.Nonempty)
    (bin : ∀ t∈T, Real.exp j ≤ W*conv ν a t) :
    Real.exp j ≤ ∑ z, a z*average W ν T (-z) := by
  have c : 0<(T.card:ℝ) := by exact_mod_cast ht.card_pos
  have lo := sum_le_sum (s:=T) bin
  have id : (∑ t∈T, W*conv ν a t)=W*∑ z, a z*(∑ t∈T, ν (t+ -z)) := by
    rw [←mul_sum]
    congr 1
    simp_rw [RichExtraction.conv_comm ν a, conv, sub_eq_add_neg]
    rw [Finset.sum_comm]
    simp_rw [mul_sum]
  rw [id] at lo
  simp only [sum_const,nsmul_eq_mul] at lo
  simp_rw [average, ←mul_div_assoc, mul_left_comm (a _) W]
  rw [←sum_div,←mul_sum,le_div_iff₀ c]
  linarith

/-- The same auxiliary law may be used at every receiver point. The two
normalizing window volumes stay explicit in the conclusion. -/
theorem restricted_sum (U V : Finset G) (a F : G→ℝ) (p : ℕ) {L K : ℝ}
    (hL : 0≤L) (ha : ∀x,0≤a x) (hF : ∀x,0≤F x) (hm : mass a=1)
    (cap : ∀x,a x≤K) (avg : L≤∑z,a z*F (-z))
    (cover : ∀ y∈V, ∀ z, 0<a z → y-z∈U) :
    (V.card:ℝ)*L^p ≤ K*∑ y∈V,∑ x∈U,F (x-y)^p := by
  have jensen := (convexOn_pow (𝕜:=ℝ) p).map_sum_le (t:= (univ:Finset G)) (w:=a)
    (p:=fun z => F (-z)) (fun i _ => ha i) hm (fun i _ => hF _)
  simp only [smul_eq_mul] at jensen
  have lower := (pow_le_pow_left₀ hL avg p).trans jensen
  have point (y : G) (hy : y∈V) : L^p ≤ K*∑ x∈U,F (x-y)^p := by
    apply lower.trans
    have changeVar := Equiv.sum_comp (Equiv.subLeft y) (fun x => a (y-x)*F (x-y)^p)
    have reidx : (∑z, a z*(F (-z))^p) = ∑x,a (y-x)*(F (x-y))^p := by
      change (∑ z:G,a (y-(y-z))*(F ((y-z)-y))^p)=_ at changeVar
      simpa using changeVar
    rw [reidx]
    calc
      _ ≤ ∑x, if x∈U then K*F (x-y)^p else 0 := by
        apply sum_le_sum
        intro x _
        by_cases hx : x∈U
        · rw [if_pos hx]
          exact mul_le_mul_of_nonneg_right (cap _) (pow_nonneg (hF _) _)
        · rw [if_neg hx]
          have az : a (y-x) ≤ 0 := by
            by_contra! pos
            exact hx (by simpa using cover y hy (y-x) pos)
          exact mul_nonpos_of_nonpos_of_nonneg az (pow_nonneg (hF _) _)
      _ = _ := by simp [mul_sum]
  have sum := sum_le_sum point
  simpa only [sum_const,nsmul_eq_mul, ←mul_sum] using sum

/-- Normalized physical lower bound for the actual convolution bin. -/
theorem restricted_floor (U V C T : Finset G) (ν a : G→ℝ) (p : ℕ) {W j P : ℝ}
    (hU : U.Nonempty) (hV : V.Nonempty) (hC : C.Nonempty) (hT : T.Nonempty)
    (hW : 0≤W) (hν : ∀x,0≤ν x) (ha : ∀x,0≤a x) (hm : mass a=1)
    (cap : ∀x,a x ≤ Real.exp P/(C.card:ℝ)) (volume : (U.card:ℝ) ≤ 2*C.card)
    (cover : ∀ y∈V, ∀ z, 0<a z → y-z∈U) (bin : ∀t∈T,Real.exp j ≤ W*conv ν a t) :
    Real.exp ((p:ℝ)*j-P)/2 ≤
      (∑ y∈V, ∑x∈U, (average W ν T (x-y))^p) / ((U.card:ℝ)*V.card) := by
  have uc : 0<(U.card:ℝ) := by exact_mod_cast hU.card_pos
  have vc : 0<(V.card:ℝ) := by exact_mod_cast hV.card_pos
  have cc : 0<(C.card:ℝ) := by exact_mod_cast hC.card_pos
  have l := restricted_sum U V a (average W ν T) p (Real.exp_pos j).le ha
    (average_nonneg T hW hν) hm cap (bin_average ν a T hT bin) cover
  have epos := Real.exp_pos P
  have jpos := pow_pos (Real.exp_pos j) p
  let M := ∑ y∈V,∑x∈U,(average W ν T (x-y))^p
  change (V.card:ℝ)*Real.exp j^p ≤ (Real.exp P/C.card)*M at l
  rw [div_mul_eq_mul_div,le_div_iff₀ cc] at l
  have vv := mul_le_mul_of_nonneg_right volume
    (mul_nonneg vc.le jpos.le)
  rw [Real.exp_sub,Real.exp_nat_mul,le_div_iff₀ (mul_pos uc vc)]
  change Real.exp j^p/Real.exp P/2*((U.card:ℝ)*V.card) ≤ M
  field_simp [epos.ne']
  nlinarith only [l,vv]

end R3.HighBinPhysical
