import R3.StoppedWindow
import R3.WindowPrice

/-! One step of the moderate-value iteration. The original source sets the
measured gain of every trial, while the running source keeps the preceding
window smoothings. The fixed translate acts only on the marked set. -/
open Finset
namespace R3.ModerateTrial
open RealShiftLaw PhysicalChart RichExtraction WeightedWindow
variable {n : ℕ} [NeZero n]

noncomputable def shiftMark (H : Finset (ZMod n)) (a : ZMod n) : Finset (ZMod n) :=
  H.map (Equiv.addRight (-a)).toEmbedding

omit [NeZero n] in
theorem shiftMark_card (H : Finset (ZMod n)) (a : ZMod n) : (shiftMark H a).card=H.card :=
  card_map _

omit [NeZero n] in
theorem shiftMark_test (H : Finset (ZMod n)) (a z : ZMod n) :
    EntropyLevel.marked (shiftMark H a) z = EntropyLevel.marked H (z+a) := by
  have iff : z∈shiftMark H a ↔ z+a∈H := by
    simp [shiftMark]
  simp [EntropyLevel.marked,iff]

theorem smooth_comm (p q : Law (ZMod n)) : p.smooth q=q.smooth p := by
  apply law_ext
  rw [smooth_val,smooth_val,conv_comm]

theorem smooth_assoc (p q r : Law (ZMod n)) : (p.smooth q).smooth r=p.smooth (q.smooth r) := by
  apply law_ext
  simp only [smooth_val,conv_assoc]

theorem smooth_swap (p q r : Law (ZMod n)) : (p.smooth q).smooth r=(p.smooth r).smooth q := by
  rw [smooth_assoc,smooth_comm q r,←smooth_assoc]

theorem next_hit (u q v : Law (ZMod n)) (H : Finset (ZMod n)) (a : ZMod n) :
    RealShiftLaw.hit (u.smooth v) q (EntropyLevel.marked (shiftMark H a)) =
      ∑ y∈H, (((u.smooth q).smooth v).val (y-a)) := by
  unfold RealShiftLaw.hit
  rw [←smooth_val,←smooth_swap u q v]
  rw [←Equiv.sum_comp (Equiv.addRight (-a)) (fun z =>
    ((u.smooth q).smooth v).val z * EntropyLevel.marked (shiftMark H a) z)]
  simp only [Equiv.coe_addRight,shiftMark_test]
  simp [EntropyLevel.marked,sub_eq_add_neg]

theorem smooth_cap (p q : Law (ZMod n)) {c : ℝ} (cap : ∀ x,p.val x≤c) (z : ZMod n) :
    (p.smooth q).val z ≤ c := by
  rw [smooth_val,conv_comm]
  exact cap_conv _ _ c cap q.nonneg q.total z

/-- The next source is capped by the actual measured peak of the original
source smoothed by this window alone. The hit forces that peak to be large. -/
theorem trial (original prior q : Law (ZMod n)) (V : Frame n)
    (H : Finset (ZMod n)) (a : ZMod n) {h : ℝ}
    (retained : h≤∑ y∈H, ((((original.smooth prior).smooth q).smooth
      (uniform V.window V.window_nonempty)).val (y-a))) :
    let v := uniform V.window V.window_nonempty
    let next := (original.smooth prior).smooth v
    ∃ z, (∀ y,(original.smooth v).val y≤(original.smooth v).val z) ∧
      (∀ y,next.val y≤(original.smooth v).val z) ∧
      h≤H.card*(original.smooth v).val z ∧
      h≤RealShiftLaw.hit next q (EntropyLevel.marked (shiftMark H a)) ∧
      next=original.smooth (prior.smooth v) := by
  dsimp only
  let v := uniform V.window V.window_nonempty
  obtain ⟨z,_,best⟩ := exists_max_image (univ : Finset (ZMod n)) (original.smooth v).val univ_nonempty
  have mx y := best y (mem_univ y)
  have cap y : ((original.smooth prior).smooth v).val y ≤ (original.smooth v).val z := by
    rw [smooth_swap original prior v]
    exact smooth_cap _ _ mx y
  refine ⟨z,mx,cap,?_,?_,smooth_assoc ..⟩
  · change h ≤ _ at retained
    refine retained.trans ?_
    calc
      (∑ y∈H, ((((original.smooth prior).smooth q).smooth v).val (y-a))) ≤
        ∑ y∈H, (original.smooth v).val z := by
          apply sum_le_sum; intro y _
          rw [smooth_swap (original.smooth prior) q v]
          exact smooth_cap _ _ cap _
      _ = _ := by simp [v]
  · rw [next_hit]
    exact retained

/-- A support enlargement of at most 2W consumes at most log(2G) of
source entropy when the last measured maximum is G/W. -/
theorem next_budget (p : Law (ZMod n)) (T : Finset (ZMod n)) (ht : T.Nonempty)
    {W G : ℝ} (wp : 0<W) (gp : 0<G) (cap : ∀z,p.val z≤G/W) (size : (T.card:ℝ)≤2*W) :
    Real.log (T.card:ℝ) - AdaptiveEntropy.entropy p.val ≤ Real.log (2*G) := by
  have en := entropy_lower_of_cap p.val p.nonneg p.total (div_pos gp wp) cap
  have sz := Real.log_le_log (by exact_mod_cast ht.card_pos : (0:ℝ)<T.card) size
  rw [Real.log_mul (by norm_num) wp.ne'] at sz
  rw [Real.log_div gp.ne' wp.ne'] at en
  rw [Real.log_mul (by norm_num) gp.ne']
  linarith

end R3.ModerateTrial
