import R3.StoppedWindow
import R3.HalfFineShell

/-! Each selected or stopped posterior supplies the strengthened shell
invariant at exactly the previous twofold radius loss. -/

open Finset
namespace R3.WeightedWindow
open RealShiftLaw LawFourier PhysicalChart
variable {n : ℕ} [NeZero n]

/-- The specific frequency, error tolerance, radius and rank used by the
returned frame refer to the stopping kernel K appearing in the input hit.
An arbitrary real law prior accounts for all preceding shifts. -/
theorem fine_from_selected (S : Frame n) (protection : DensePhysical.Protected S) (R : ℕ)
    (u q prior K : Law (ZMod n)) (H : Finset (ZMod n)) (k : ℕ) {e h : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hk : cutoff (alg u H) e ≤ k)
    (retained : h ≤ forward (q.smooth prior) (steps K k (forward u (EntropyLevel.marked H))) 0)
    (dimension : ∀ F ⊆ (LawFourier.detected K).image EntropyLevel.frequency,
      PhaseFrame.rieszBound S.window F → F.card ≤ R) :
    ∃ V : Frame n, FinePhysicalShell.Fine V ∧ V.rank ≤ S.rank+R ∧ V.window ⊆ S.window ∧
      V.radius = min (S.radius/(PhaseFrame.divisor S.rank R (tolerance e):ℝ))
        (PhaseFrame.newRadius (tolerance e) R)/2 ∧
      ∃ a, h-e ≤ ∑ y ∈ H, (((u.smooth q).smooth (RealShiftLaw.uniform V.window
        V.window_nonempty)).val (y-a)) := by
  obtain ⟨_,_,nt,nt1,cut⟩ := cutoff_spec (A := alg u H) he he1
  obtain ⟨raw,rank,inside,rad,phase⟩ := PhaseFrame.short_frame S protection R
    (LawFourier.detected K) nt dimension
  obtain ⟨V,vRank,vSub,vRad,vProt⟩ := FinePhysicalShell.exists_half_radius_fine raw
  refine ⟨V,vProt,vRank.le.trans rank,vSub.trans inside,vRad.trans (by rw [rad]),?_⟩
  apply original_mark u q prior K k V.window H V.window_nonempty
  intro b hb
  let f := forward u (EntropyLevel.marked H)
  have drift x : steps K k f x - e ≤ steps K k f (x+b) := by
    have d := drift_real K k f x b nt.le nt1 (fun x => (forward_mark_bounds u H x).1)
      (fun x => (forward_mark_bounds u H x).2) (phase b (vSub hb))
    have c := cut k hk
    change 2*((1/2:ℝ)^k*alg u H) + 4*Real.pi*tolerance e*(1+(1/2:ℝ)^k*alg u H) ≤ e at c
    change steps K k f x - (2*((1/2:ℝ)^k*alg u H) +
      4*Real.pi*tolerance e*(1+(1/2:ℝ)^k*alg u H)) ≤ _ at d
    linarith
  let rx := q.smooth prior
  have av := sum_le_sum (s := (univ : Finset (ZMod n))) (fun x _ =>
    mul_le_mul_of_nonneg_left (drift x) (rx.nonneg x))
  simp only [mul_sub,sum_sub_distrib,←sum_mul,rx.total,one_mul] at av
  change h ≤ ∑ x, rx.val x * steps K k f (0+x) at retained
  simp only [zero_add] at retained
  change h-e ≤ ∑ x, rx.val x*steps K k f (b+x)
  simpa only [add_comm b] using (show h-e ≤ ∑ x, rx.val x*steps K k f (x+b) by linarith)


/-- All inputs are expressed as the actual stopping kernel and its physical
history; the result directly measures the original translated marked set. -/
theorem fine_from_stopped (S : Frame n) (protection : DensePhysical.Protected S) (R : ℕ)
    (u q p₁ q₁ past K : Law (ZMod n)) (H : Finset (ZMod n)) (k : ℕ) {e h : ℝ}
    (hp : p₁.val=(u.smooth past).val) (hq : q₁.val=(q.smooth past).val)
    (he : 0<e) (he1 : e≤1) (hk : cutoff (alg u H) e ≤ k)
    (retained : h ≤ hit p₁ (iterateLaw q₁ K k) (EntropyLevel.marked H))
    (dimension : ∀ F ⊆ (detected K).image EntropyLevel.frequency,
      PhaseFrame.rieszBound S.window F → F.card ≤ R) :
    ∃ V : Frame n, FinePhysicalShell.Fine V ∧ V.rank≤S.rank+R ∧ V.window⊆S.window ∧
      V.radius=min (S.radius/(PhaseFrame.divisor S.rank R (tolerance e):ℝ))
        (PhaseFrame.newRadius (tolerance e) R)/2 ∧
      ∃ a, h-e ≤ ∑ y∈H, (((u.smooth q).smooth (uniform V.window V.window_nonempty)).val (y-a)) := by
  exact fine_from_selected S protection R u q (past.smooth past) K H k he he1 hk
    (retained.trans_eq (stopped_hit _ _ _ _ _ _ _ _ hp hq)) dimension

end R3.WeightedWindow
