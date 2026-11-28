import R3.PhysicalTangentSift
import R3.HighBinPhysical

/-! Partition sums of the physical weighted/uniform tangent selection,
with both window volumes and the level-set size divided out. -/

open scoped BigOperators
open Finset R3.RichExtraction R3.ProductSift R3.TangentTable R3.HighBinPhysical
namespace R3.TangentPartition
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def value (W : ℝ) (ν : G → ℝ) (T U V : Finset G) (p : ℕ) : ℝ :=
  (∑ y∈V,∑ x∈U,(average W ν T (x-y))^p)/((U.card:ℝ)*V.card)

omit [DecidableEq G] in
theorem table_signal (W : ℝ) (ν : G → ℝ) (T U V : Finset G) (ht : T.Nonempty) (x : U) (y : V) :
    pairValue (left U W ν) (right V T) (x,y) = (T.card:ℝ)*average W ν T (x.val-y.val) := by
  have c : (T.card:ℝ)≠0 := Nat.cast_ne_zero.mpr ht.card_ne_zero
  have h := Equiv.sum_comp (Equiv.subLeft y.val)
    (fun t => W*ν (t+(x.val-y.val))*mask T t)
  have eq : pairValue (left U W ν) (right V T) (x,y) =
      ∑ t,W*ν (t+(x.val-y.val))*mask T t := by
    rw [←h]
    unfold pairValue
    apply sum_congr rfl
    intro w _
    simp only [left,right,Equiv.subLeft_apply]
    congr 2
    abel
  rw [eq]
  simp only [average,mask,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]
  rw [←mul_sum]
  field_simp

omit [DecidableEq G] in
theorem partition_eq (W : ℝ) (ν : G → ℝ) (T U V : Finset G)
    (ht : T.Nonempty) (hu : U.Nonempty) (hv : V.Nonempty) (p : ℕ) :
    Z W ν T U V p = ((U.card:ℝ)*V.card)*(T.card:ℝ)^p*value W ν T U V p := by
  classical
  have cu : (U.card:ℝ)≠0 := Nat.cast_ne_zero.mpr hu.card_ne_zero
  have cv : (V.card:ℝ)≠0 := Nat.cast_ne_zero.mpr hv.card_ne_zero
  simp only [Z,partition,Fintype.sum_prod_type,table_signal W ν T U V ht,mul_pow]
  rw [sum_comm]
  simp_rw [←mul_sum]
  rw [←sum_subtype V (p:=fun y=>y∈V) (fun _ => Iff.rfl) (fun y => ∑x : U,(average W ν T (x.val-y))^p)]
  have each (y:G) : (∑ x : U,(average W ν T (x.val-y))^p)=∑ x∈U,(average W ν T (x-y))^p :=
    (sum_subtype U (p:=fun x=>x∈U) (fun _ => Iff.rfl) (fun x => (average W ν T (x-y))^p)).symm
  simp_rw [each]
  unfold value
  field_simp

omit [DecidableEq G] [Fintype G] in
theorem average_cap (W K : ℝ) (ν : G → ℝ) (T : Finset G) (ht : T.Nonempty)
    (cap : ∀ x,W*ν x≤ Real.exp K) (x : G) :
    average W ν T x ≤ Real.exp K := by
  have ct : 0<(T.card:ℝ) := Nat.cast_pos.mpr ht.card_pos
  apply (div_le_iff₀ ct).mpr
  rw [mul_sum]
  simpa [mul_comm] using sum_le_sum (s:=T) (fun t _ => cap (t+x))

omit [DecidableEq G] in
theorem average_set_cap (W : ℝ) (ν : G → ℝ) (T : Finset G) (ht : T.Nonempty)
    (hW : 0≤W) (hn : ∀x,0≤ν x) (hm : mass ν=1) (x : G) :
    average W ν T x ≤ W/T.card := by
  have ct : 0<(T.card:ℝ) := Nat.cast_pos.mpr ht.card_pos
  have full : ∑ t,ν (t+x)=1 := (Equiv.sum_comp (Equiv.addRight x) ν).trans hm
  have part : ∑t∈T,ν (t+x)≤ 1 := full ▸ sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => hn _)
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left part hW) ct.le

end R3.TangentPartition
