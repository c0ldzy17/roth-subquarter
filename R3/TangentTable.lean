import R3.ProductSift
import R3.SparseFirstLevel

/-! The two physical windows of a tangent sift.  Each selected left
fiber is an actual law on the group, and the right fiber is precisely
uniform on a subset of its window. -/

open scoped BigOperators
open Finset R3.RichExtraction R3.ProductSift R3.TupleSelection
namespace R3.TangentTable
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def extend (U : Finset G) (f : U → ℝ) (x : G) : ℝ :=
  if hx : x∈U then f ⟨x,hx⟩ else 0

omit [AddCommGroup G] in
theorem extend_sum (U : Finset G) (f : U → ℝ) (a : G → ℝ) :
    (∑ x,extend U f x*a x) = ∑ x : U,f x*a x := by
  classical
  calc
    _ = ∑ x∈U,extend U f x*a x := (sum_subset (subset_univ _) (by
      intro x _ hx
      simp [extend,hx])).symm
    _ = _ := by
      rw [sum_subtype U (F:=inferInstanceAs (Fintype U)) (fun _ => Iff.rfl)]
      simp [extend]

noncomputable def left (U : Finset G) (W : ℝ) (ν : G → ℝ) (x : U) (s : G) :=
  W * ν (x.val-s)
noncomputable def right (V T : Finset G) (y : V) (s : G) := mask T (y.val-s)

noncomputable def Z (W : ℝ) (ν : G → ℝ) (T U V : Finset G) (p : ℕ) :=
  partition (left U W ν) (right V T) p

omit [DecidableEq G] in
theorem left_row (U : Finset G) (W : ℝ) (ν : G → ℝ) (hn : mass ν=1) (x : U) :
    ∑ s,left U W ν x s = W := by
  simp only [left,←mul_sum]
  have h := Equiv.sum_comp (Equiv.subLeft x.val) ν
  change ∑ s,ν (x.val-s) = mass ν at h
  rw [h,hn,mul_one]

omit [DecidableEq G] in
theorem right_row (V T : Finset G) (y : V) : ∑ s,right V T y s=(T.card:ℝ) := by
  have h := Equiv.sum_comp (Equiv.subLeft y.val) (mask T)
  exact h.trans (mass_mask T)

omit [DecidableEq G] in
theorem pair_eq (W : ℝ) (ν : G → ℝ) (T U V : Finset G) (x : U) (y : V) :
    pairValue (left U W ν) (right V T) (x,y) =
      ∑ z, W*ν (z-y.val)*mask T (z-x.val) := by
  have h := Equiv.sum_comp (Equiv.subLeft (x.val+y.val))
    (fun z => W*ν (z-y.val)*mask T (z-x.val))
  simp only [Equiv.subLeft_apply] at h
  convert h using 1
  apply sum_congr rfl
  intro w _
  simp only [left,right]
  congr 2 <;> abel

theorem physical_product (W : ℝ) (ν : G → ℝ) (T U V : Finset G) (f : U → ℝ) (g : V → ℝ) :
    (∑ x : U, ∑ y : V,(f x*g y)*pairValue (left U W ν) (right V T) (x,y)) =
      W*(T.card:ℝ)*∑ z,conv (extend V g) ν z*conv (extend U f) (normalize (mask T)) z := by
  classical
  simp_rw [pair_eq,Finset.mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2; ext y; rw [sum_comm]
  rw [sum_comm]
  simp only [conv,extend_sum]
  apply sum_congr rfl
  intro z _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have h := mass_times_normalize (mask_nonneg T) (z-x.val)
  rw [mass_mask] at h
  rw [←h]
  ring

noncomputable def retained (T V : Finset G) {p : ℕ} (v : Fin p → G) : Finset G :=
  V.filter (fun y => ∀ i,y-v i∈T)

omit [Fintype G] in
theorem right_fiber (T V : Finset G) {p : ℕ} (v : Fin p → G) (y : V) :
    fiber (right V T) v y = mask (retained T V v) y := by
  classical
  simp only [fiber,right,mask,retained,mem_filter,y.property,true_and]
  split_ifs with h
  · exact prod_eq_one (fun i _ => ite_eq_left (h i))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem right_mass (T V : Finset G) {p : ℕ} (v : Fin p → G) :
    ∑ y : V,fiber (right V T) v y = ((retained T V v).card:ℝ) := by
  simp_rw [right_fiber]
  rw [←sum_subtype V (p:=fun x => x∈V) (fun _ => Iff.rfl)]
  rw [←mass_mask (retained T V v)]
  apply sum_subset (subset_univ V)
  intro y _ hy
  simp [mask,retained,hy]

theorem right_law (T V : Finset G) {p : ℕ} (v : Fin p → G) :
    extend V (fun y => fiber (right V T) v y/(∑ j,fiber (right V T) v j)) =
      normalize (mask (retained T V v)) := by
  rw [right_mass]
  funext y
  by_cases h : y∈V
  · simp [extend,h,right_fiber,RichExtraction.normalize,mass_mask]
  · simp [extend,RichExtraction.normalize,mask,retained,h]

end R3.TangentTable
