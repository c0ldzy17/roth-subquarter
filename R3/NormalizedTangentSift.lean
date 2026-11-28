import R3.TangentPartition

/-! The physical mixed tangent witness, stated in the normalized local
moments.  No loss here involves the ambient group cardinality. -/

open scoped BigOperators
open Finset R3.RichExtraction R3.TangentTable R3.TangentPartition
namespace R3.NormalizedTangentSift
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem select (W K : ℝ) (ν : G → ℝ) (T U V : Finset G) (p : ℕ) {ε : ℝ}
    (hW : 0<W) (hn : ∀ x,0≤ν x) (hm : mass ν=1) (cap : ∀ x,W*ν x≤Real.exp K)
    (hT : T.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty)
    (he : 0<ε) (he' : ε<1) (pos : ∀ k,0<value W ν T U V k) :
    ∃ (ξ : G → ℝ) (R : Finset G), (∀ x,0≤ξ x) ∧ mass ξ=1 ∧
      (∀ x∉U,ξ x=0) ∧ R.Nonempty ∧ R⊆V ∧
      (∀ x, (U.card:ℝ)*ξ x ≤ Real.exp ((p:ℝ)*K) *
        (4/ε^2)*(value W ν T U V (p+2)/(value W ν T U V (p+1))^2)) ∧
      (V.card:ℝ)/R.card ≤ (W/T.card)^p *
        (4/ε^2)*(value W ν T U V (p+2)/(value W ν T U V (p+1))^2) ∧
      (1-ε)*value W ν T U V (p+1)/value W ν T U V p ≤
        W*∑ z,conv ν (RichExtraction.normalize (mask R)) z*
          conv (RichExtraction.normalize (mask T)) ξ z := by
  have zp := partition_eq W ν T U V hT hU hV
  have hcT := (Nat.cast_pos (α:=ℝ)).mpr hT.card_pos
  have hcU := (Nat.cast_pos (α:=ℝ)).mpr hU.card_pos
  have hcV := (Nat.cast_pos (α:=ℝ)).mpr hV.card_pos
  have hz (k : ℕ) : 0<Z W ν T U V k := by rw [zp]; positivity [pos k]
  obtain ⟨ξ,R,nx,mx,sx,live,sub,pc,rc,win⟩ := PhysicalTangentSift.select W K ν T U V p
    hW hn hm cap hT hU hV he he' (hz _) (hz _) (hz _)
  refine ⟨ξ,R,nx,mx,sx,live,sub,?_,?_,?_⟩
  · intro x
    apply (mul_le_mul_of_nonneg_left (pc x) hcU.le).trans_eq
    simp only [zp,pow_add,pow_one]
    field_simp
  · have rc' := mul_le_mul_of_nonneg_left rc hcV.le
    rw [←div_eq_mul_inv] at rc'
    apply rc'.trans_eq
    simp only [zp,pow_add,pow_one,div_pow]
    field_simp
  · apply le_trans (le_of_eq ?_) win
    simp only [zp,pow_add,pow_one]
    field_simp

end R3.NormalizedTangentSift
