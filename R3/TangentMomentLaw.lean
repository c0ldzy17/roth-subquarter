import R3.TangentPartition
import R3.TangentPayment

/-! The normalized tangent samples are an actual probability law on
the product of the two finite windows. Their log moment enjoys the
geometric bin floor at every integral order. -/

open scoped BigOperators
open Finset R3.RichExtraction R3.TangentPartition R3.HighBinPhysical R3.MixedMoment
namespace R3.TangentMomentLaw
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def base (U V : Finset G) (_ : U × V) : ℝ := 1/((U.card:ℝ)*V.card)
noncomputable def score (W : ℝ) (ν : G→ℝ) (T U V : Finset G) (xy : U × V) : ℝ :=
  average W ν T (xy.1.val-xy.2.val)

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem base_pos {U V : Finset G} (hu : U.Nonempty) (hv : V.Nonempty) (xy : U × V) :
    0<base U V xy := by
  have cu := (Nat.cast_pos (α:=ℝ)).mpr hu.card_pos
  have cv := (Nat.cast_pos (α:=ℝ)).mpr hv.card_pos
  exact one_div_pos.mpr (mul_pos cu cv)

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem total {U V : Finset G} (hu : U.Nonempty) (hv : V.Nonempty) :
    ∑ xy,base U V xy=1 := by
  have cu := (Nat.cast_pos (α:=ℝ)).mpr hu.card_pos
  have cv := (Nat.cast_pos (α:=ℝ)).mpr hv.card_pos
  simp [base,Fintype.card_prod]
  field_simp

omit [Fintype G] [DecidableEq G] in
theorem moment_eq (W : ℝ) (ν : G→ℝ) (T U V : Finset G) (p : ℕ) :
    moment (base U V) (score W ν T U V) p=value W ν T U V p := by
  classical
  simp only [moment,Fintype.sum_prod_type,base,score,←mul_sum,one_div]
  rw [sum_comm]
  have each (y:G) : (∑ x : U,(average W ν T (x.val-y))^p)=∑ x∈U,(average W ν T (x-y))^p :=
    (sum_subtype U (p:=fun x=>x∈U) (fun _ => Iff.rfl) (fun x => (average W ν T (x-y))^p)).symm
  simp_rw [each]
  rw [←sum_subtype V (p:=fun y=>y∈V) (fun _ => Iff.rfl) (fun y=>∑x∈U,(average W ν T (x-y))^p)]
  unfold value
  ring

omit [Fintype G] [DecidableEq G] in
theorem live {W : ℝ} (ν : G→ℝ) (T U V : Finset G) (hu : U.Nonempty) (hv : V.Nonempty)
    (hp : 0<value W ν T U V 1) :
    ∃ xy,0<base U V xy ∧ 0<score W ν T U V xy := by
  rw [←moment_eq] at hp
  by_contra! h
  apply hp.not_ge
  apply sum_nonpos
  intro xy _
  simpa only [pow_one] using mul_nonpos_of_nonneg_of_nonpos (base_pos hu hv xy).le (h xy (base_pos hu hv xy))

theorem floor (U V C T : Finset G) (ν a : G→ℝ) (p : ℕ) {W j P : ℝ}
    (hU : U.Nonempty) (hV : V.Nonempty) (hC : C.Nonempty) (hT : T.Nonempty)
    (hW : 0≤W) (hν : ∀x,0≤ν x) (ha : ∀x,0≤a x) (hm : mass a=1)
    (cap : ∀x,a x ≤ Real.exp P/(C.card:ℝ)) (volume : (U.card:ℝ) ≤ 2*C.card)
    (cover : ∀ y∈V, ∀ z, 0<a z → y-z∈U) (bin : ∀t∈T,Real.exp j ≤ W*conv ν a t) :
    0<value W ν T U V p ∧
      (p:ℝ)*j-P-Real.log 2≤Real.log (moment (base U V) (score W ν T U V) p) := by
  have h := restricted_floor U V C T ν a p hU hV hC hT hW hν ha hm cap volume cover bin
  change Real.exp ((p:ℝ)*j-P)/2≤value W ν T U V p at h
  have hpos : 0<Real.exp ((p:ℝ)*j-P)/2 := by positivity
  refine ⟨hpos.trans_le h,?_⟩
  rw [moment_eq]
  simpa only [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ)≠0),Real.log_exp]
    using Real.log_le_log hpos h

end R3.TangentMomentLaw
