import R3.PhysicalRepeatCarrier
import R3.MomentStateLevels

/-! A fixed-source epoch state. The auxiliary law lives on a fine
physical window (up to translation), with a carried pointwise entropy price.
The next cold law is exactly uniform on the retained tangent fiber. -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.FinePhysicalShell R3.ColdFineGeometry R3.RichAnchor
open R3.RichExtraction R3.MixedMoment R3.RealShiftLaw R3.TangentPayment R3.PhysicalRepeatCarrier
namespace R3.ColdPhysicalState
variable {n : ℕ} [NeZero n]

structure Node (n : ℕ) [NeZero n] where
  C : Frame n
  fine : Fine C
  o : ZMod n
  aux : Law (ZMod n)
  P : ℝ
  pos : 0≤P
  cap : ∀ z,aux.val z≤Real.exp P/(C.window.card:ℝ)
  support : ∀ z,0<aux.val z → z∈translate o C.window

noncomputable def Node.law (ν : Law (ZMod n)) (s : Node n) : Law (ZMod n) where
  val := conv ν.val s.aux.val
  total := by change mass (conv _ _)=1; rw [mass_conv,show mass ν.val=1 from ν.total,
    show mass s.aux.val=1 from s.aux.total,one_mul]
  nonneg := RichExtraction.conv_nonneg ν.nonneg s.aux.nonneg

theorem Node.law_cap {ν : Law (ZMod n)} (s : Node n) {W K : ℝ} (hW : 0<W)
    (hK : ∀z,W*ν.val z≤Real.exp K) (z : ZMod n) :
    W*(s.law ν).val z≤Real.exp K := by
  have hh (y:ZMod n) : ν.val y≤Real.exp K/W := (le_div_iff₀ hW).mpr (by simpa [mul_comm] using hK y)
  have cc := cap_conv ν.val s.aux.val _ hh s.aux.nonneg s.aux.total z
  exact (le_div_iff₀ hW).mp cc |> fun h => by simpa only [Node.law,mul_comm] using h

theorem Node.levels (ν : Law (ZMod n)) (s : Node n) {W K t a₀ u : ℝ}
    (hW : 0<W) (ht : 1<t) (h0 : 0<a₀) (hk : ∀z,W*ν.val z≤Real.exp K)
    (strong : a₀≤energy W t (s.law ν).val) :
    let a := energy W t (s.law ν).val
    let θ := MomentStateLevels.fraction t a₀
    (∃ H : Finset (ZMod n), H.Nonempty ∧ (∀ z∈H,Real.exp (a/2)≤W*(s.law ν).val z) ∧
      θ*Real.exp ((t-1)*(a-u)) ≤ ∑ z∈H,(s.law ν).val z) ∨
    ∃ (j : ℕ) (T : Finset (ZMod n)), T.Nonempty ∧ u-1<(j:ℝ) ∧ (j:ℝ)≤K ∧
      (∀ z∈T, Real.exp (j:ℝ)≤W*(s.law ν).val z ∧ W*(s.law ν).val z≤Real.exp ((j:ℝ)+1)) ∧
      (j:ℝ)≤Real.log (W/T.card) ∧
      Real.log (W/T.card)≤t*((j:ℝ)+1)-(t-1)*a+2*Real.log (1+(j:ℝ))-Real.log (θ/2) :=
  MomentStateLevels.split_law (s.law ν) hW ht h0 strong (s.law_cap hW hk)

theorem Node.high (ν : Law (ZMod n)) (s : Node n) (H : ℕ)
    (T : Finset (ZMod n)) {W K j x q d : ℝ} (ht : T.Nonempty) (hW : 0<W)
    (hk : ∀z,W*ν.val z≤Real.exp K) (bin : ∀z∈T,Real.exp j≤W*(s.law ν).val z)
    (hj : 0<j) (hx : 0<x) (hx' : x≤1) (hq : 1<q) :
    Nonempty (Choice s.C H s.o T W s.P K j x q d ν.val) := by
  exact PhysicalRepeatCarrier.select s.C s.fine H s.o T ν.val s.aux.val ht hW ν.nonneg ν.total hk
    s.aux.nonneg s.aux.total s.cap s.support bin s.pos hj hx hx' hq

noncomputable def next {ν : Law (ZMod n)} {s : Node n} {H : ℕ} {T : Finset (ZMod n)}
    {W K j x q d P' : ℝ} (z : Choice s.C H s.o T W s.P K j x q d ν.val)
    (hP : 0≤P') (price : Real.log ((z.V.window.card:ℝ)/z.R.card) ≤ P') : Node n where
  C := z.V
  fine := z.fine
  o := 0
  aux :=
    { val := RichExtraction.normalize (mask z.R)
      nonneg := norm_nonneg (mask_nonneg _)
      total := normalize_mass (by rw [mass_mask]; exact Nat.cast_pos.mpr z.live.card_pos) }
  P := P'
  pos := hP
  cap := by
    intro g
    have c := (Nat.cast_pos (α:=ℝ)).mpr z.V.window_nonempty.card_pos
    have r := (Nat.cast_pos (α:=ℝ)).mpr z.live.card_pos
    have pr := (Real.log_le_iff_le_exp (div_pos c r)).mp price
    change RichExtraction.normalize (mask z.R) g≤_
    apply (le_div_iff₀ c).mpr
    rw [RichExtraction.normalize,mass_mask]
    by_cases h : g∈z.R
    · simpa [mask,h,div_eq_mul_inv,mul_comm] using pr
    · simp [mask,h,Real.exp_nonneg]
  support := by
    intro g h
    rw [mem_translate,sub_zero]
    apply z.inside
    by_contra notin
    change 0<RichExtraction.normalize (mask z.R) g at h
    simp [RichExtraction.normalize,mask,notin] at h

end R3.ColdPhysicalState
