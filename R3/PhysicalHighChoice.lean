import R3.TangentMomentLaw
import R3.NormalizedTangentSift

/-! From an actual marked high bin to a simultaneous pair of new
physical laws, including both entropy prices and the rich/cold energy decision. -/

open scoped BigOperators
open Finset R3.RichExtraction R3.MixedMoment R3.TangentPayment R3.TangentMomentLaw
open R3.TangentPartition R3.HighBinPhysical
namespace R3.PhysicalHighChoice
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem select (U V C T : Finset G) (ν a : G→ℝ) {W P K j x q d : ℝ}
    (hU : U.Nonempty) (hV : V.Nonempty) (hC : C.Nonempty) (hT : T.Nonempty)
    (hW : 0<W) (hν : ∀z,0≤ν z) (mν : mass ν=1) (hK : ∀z,W*ν z≤Real.exp K)
    (ha : ∀z,0≤a z) (hm : mass a=1) (cap : ∀z,a z ≤ Real.exp P/(C.card:ℝ))
    (volume : (U.card:ℝ) ≤ 2*C.card) (cover : ∀ y∈V, ∀ z, 0<a z → y-z∈U)
    (bin : ∀t∈T,Real.exp j ≤ W*conv ν a t) (hP : 0≤P) (hj : 0<j)
    (hx : 0<x) (hx' : x≤1) (hq : 1<q) :
    let p := samples P x j
    let b := Real.log (W/T.card)
    ∃ (ξ : G → ℝ) (R : Finset G), (∀ z,0≤ξ z) ∧ mass ξ=1 ∧
      (∀ z∉U,ξ z=0) ∧ R.Nonempty ∧ R⊆V ∧
      (∀ z, (U.card:ℝ)*ξ z ≤ Real.exp (P+(p:ℝ)*(K-j)+b+Real.log 128)) ∧
      Real.log ((V.card:ℝ)/R.card) ≤ P+(p:ℝ)*(b-j)+b+Real.log 128 ∧
      (3/4:ℝ)*Real.exp ((1-x)*j) ≤ W*∑ z,
        conv ν (RichExtraction.normalize (mask R)) z*conv (RichExtraction.normalize (mask T)) ξ z ∧
      (b-j+d*j ≤ energy W (q/(q-1)) (conv (RichExtraction.normalize (mask T)) ξ) ∨
       q*(1-x)*j-(b-j)-d*j+q*Real.log (3/4:ℝ) ≤
        (q-1)*energy W q (conv ν (RichExtraction.normalize (mask R)))) := by
  let p := samples P x j
  let b := Real.log (W/T.card)
  let w := base U V
  let F := score W ν T U V
  let M := value W ν T U V
  have fl := TangentMomentLaw.floor U V C T ν a
  have all (k : ℕ) := fl k hU hV hC hT hW.le hν ha hm cap volume cover bin
  have pos (k:ℕ) : 0<M k := (all k).1
  have lw : ∃i,0<w i ∧ 0<F i := TangentMomentLaw.live ν T U V hU hV (pos 1)
  have nw (i : U×V) : 0≤w i := (base_pos hU hV i).le
  have nf (i : U×V) : 0≤F i := average_nonneg T hW.le hν _
  have slopeLower : (1-x)*j ≤ slope w F p :=
    selected_slope w F nw nf lw (total hU hV) hP hx hj (fun k _ => (all k).2)
  have ct := (Nat.cast_pos (α:=ℝ)).mpr hT.card_pos
  have cu := (Nat.cast_pos (α:=ℝ)).mpr hU.card_pos
  have cv := (Nat.cast_pos (α:=ℝ)).mpr hV.card_pos
  have eb : Real.exp b=W/T.card := Real.exp_log (div_pos hW ct)
  have fit (i : U×V) : F i≤Real.exp b := eb ▸ average_set_cap W ν T hT hW.le hν mν _
  have tilt := log_tilt_fee w F nw nf lw p fit
    ((mul_nonneg (sub_nonneg.mpr hx') hj.le).trans slopeLower) (all p).2
  let D := M (p+2)/(M (p+1))^2
  have pd : 0<D := div_pos (pos _) (sq_pos_of_pos (pos _))
  have price : Real.log D ≤ P+Real.log 2-(p:ℝ)*j+b := by
    simpa only [w,F,moment_eq] using tilt
  obtain ⟨ξ,R,nr,mr,sr,liveR,subR,leftCap,rightCap,ip⟩ :=
    NormalizedTangentSift.select W K ν T U V p hW hν mν hK hT hU hV
      (by norm_num : (0:ℝ)<1/4) (by norm_num) pos
  have e : Real.exp (slope w F p)=M (p+1)/M p := by
    rw [MixedMoment.slope,Real.exp_sub]
    simp only [w,F,moment_eq]
    change Real.exp (Real.log (M (p+1)))/Real.exp (Real.log (M p))=_
    rw [Real.exp_log (pos _),Real.exp_log (pos _)]
  have lower : (3/4:ℝ)*Real.exp (slope w F p) ≤ W*∑ z,
      conv ν (RichExtraction.normalize (mask R)) z*conv (RichExtraction.normalize (mask T)) ξ z := by
    rw [e]
    convert ip using 1 <;> norm_num <;> ring
  refine ⟨ξ,R,nr,mr,sr,liveR,subR,?_,?_,?_,?_⟩
  · intro z
    by_cases hz : 0<(U.card:ℝ)*ξ z
    · apply (Real.log_le_iff_le_exp hz).mp
      apply tangent_cost hz pd _ price
      convert leftCap z using 1 <;> norm_num <;> ring
    · exact (le_of_not_gt hz).trans (Real.exp_pos _).le
  · apply tangent_cost (div_pos cv (Nat.cast_pos.mpr liveR.card_pos)) pd _ price
    have pk : Real.exp ((p:ℝ)*b)=(W/T.card)^p := by rw [Real.exp_nat_mul,eb]
    rw [pk]
    convert rightCap using 1 <;> norm_num <;> ring
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr slopeLower) (by norm_num)).trans lower
  · exact rich_or_cold _ _ (conv_nonneg hν (norm_nonneg (mask_nonneg R)))
      (conv_nonneg (norm_nonneg (mask_nonneg T)) nr) hW hq lower slopeLower

end R3.PhysicalHighChoice
