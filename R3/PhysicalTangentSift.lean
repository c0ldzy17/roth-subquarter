import R3.TangentTable

/-! A weighted/uniform physical tangent sift.  Both output laws live
on the original group.  Their common convolution inner product and both
pointwise prices are measured by exactly the same three partition sums. -/

open scoped BigOperators
open Finset R3.RichExtraction R3.ProductSift R3.TupleSelection R3.TangentTable
namespace R3.PhysicalTangentSift
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem select (W K : ℝ) (ν : G → ℝ) (T U V : Finset G) (p : ℕ) {ε : ℝ}
    (hW : 0<W) (hn : ∀ x,0≤ν x) (hm : mass ν=1) (cap : ∀ x,W*ν x≤Real.exp K)
    (hT : T.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty)
    (he : 0<ε) (he' : ε<1)
    (z0 : 0<Z W ν T U V p) (z1 : 0<Z W ν T U V (p+1)) (z2 : 0<Z W ν T U V (p+2)) :
    ∃ (ξ : G → ℝ) (R : Finset G), (∀ x,0≤ξ x) ∧ mass ξ=1 ∧
      (∀ x∉U,ξ x=0) ∧ R.Nonempty ∧ R⊆V ∧
      (∀ x, ξ x≤Real.exp ((p:ℝ)*K) *
        (4*Z W ν T U V (p+2)*(V.card*(T.card:ℝ)^p)/((Z W ν T U V (p+1))^2*ε^2))) ∧
      (R.card:ℝ)⁻¹ ≤ 4*Z W ν T U V (p+2)*(U.card*W^p)/((Z W ν T U V (p+1))^2*ε^2) ∧
      (1-ε)*Z W ν T U V (p+1)/(T.card*Z W ν T U V p) ≤
        W*∑ z,conv ν (RichExtraction.normalize (mask R)) z*
          conv (RichExtraction.normalize (mask T)) ξ z := by
  classical
  let a := left U W ν
  let b := right V T
  have ha (x : U) (s : G) : 0≤a x s := mul_nonneg hW.le (hn _)
  have hb (y : V) (s : G) : 0≤b y s := mask_nonneg T _
  have ac : ∑ x : U,(∑ s,a x s)^p=(U.card:ℝ)*W^p := by
    simp [a,left_row U W ν hm]
  have bc : ∑ y : V,(∑ s,b y s)^p=(V.card:ℝ)*(T.card:ℝ)^p := by
    simp [b,right_row]
  have hUc : 0<(U.card:ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hVc : 0<(V.card:ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hTc : 0<(T.card:ℝ) := Nat.cast_pos.mpr hT.card_pos
  obtain ⟨v,hv,hs,hl,hr⟩ := select_tuple a b ha hb p he he' z0 z1 z2
    (ac ▸ mul_pos hUc (pow_pos hW _)) (bc ▸ mul_pos hVc (pow_pos hTc _))
  rw [factor_row] at hv
  have hleft : 0<∑ x,fiber a v x := pos_of_mul_pos_left hv
    (sum_nonneg fun y _ => fiber_nonneg hb v y)
  have hright : 0<∑ y,fiber b v y := pos_of_mul_pos_right hv
    (sum_nonneg fun x _ => fiber_nonneg ha v x)
  let r := retained T V v
  let f := fun x => fiber a v x/(∑ i,fiber a v i)
  let ξ := extend U f
  have fn (x : U) : 0≤f x := div_nonneg (fiber_nonneg ha v x) hleft.le
  have capF (x : U) : fiber a v x ≤ Real.exp ((p:ℝ)*K) := by
    rw [Real.exp_nat_mul]
    calc
      _ ≤ ∏ i : Fin p,Real.exp K := prod_le_prod₀ (fun i _ => ha _ _) (fun i _ => cap _)
      _ = _ := by simp
  have hrm : ∑ y,fiber b v y=(r.card:ℝ) := right_mass T V v
  rw [bc] at hl
  rw [ac,hrm] at hr
  have nr (x : G) : 0≤ξ x := by
    by_cases hx : x∈U
    · simpa [ξ,extend,hx] using fn ⟨x,hx⟩
    · simp [ξ,extend,hx]
  have mx : mass ξ=1 := by
    have m := extend_sum U f (fun _ => 1)
    simp only [mul_one] at m
    change (∑ x,extend U f x)=1
    rw [m]
    simp only [f,←sum_div,div_self hleft.ne']
  refine ⟨ξ,r,nr,mx,(fun x hx => by simp [ξ,extend,hx]),?_,?_,?_,hr,?_⟩
  · exact card_pos.mp (Nat.cast_pos.mp (hrm ▸ hright))
  · exact filter_subset _ _
  · intro x
    by_cases hx : x∈U
    · change extend U f x≤_
      rw [extend,dite_eq_left hx]
      change fiber a v ⟨x,hx⟩/(∑ i,fiber a v i)≤_
      rw [div_eq_mul_inv]
      exact mul_le_mul (capF _) hl (inv_nonneg.mpr hleft.le) (Real.exp_pos _).le
    · have hk := (inv_nonneg.mpr hleft.le).trans hl
      change extend U f x≤_
      rw [extend,dite_eq_right hx]
      exact mul_nonneg (Real.exp_pos _).le hk
  · rw [conditional_product] at hs
    have t := physical_product W ν T U V f (fun y => fiber b v y/(∑ j,fiber b v j))
    rw [right_law] at t
    change (1-ε)*(Z W ν T U V (p+1)/Z W ν T U V p)≤_ at hs
    rw [t] at hs
    rw [conv_comm ν,conv_comm (RichExtraction.normalize (mask T))]
    apply (div_le_iff₀ (mul_pos hTc z0)).mpr
    rw [←mul_div_assoc] at hs
    have hs' := (div_le_iff₀ z0).mp hs
    convert hs' using 1
    ring

end R3.PhysicalTangentSift
