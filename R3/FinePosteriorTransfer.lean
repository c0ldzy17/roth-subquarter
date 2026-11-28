import R3.AdaptiveWindowTransfer
import R3.FineWeightedWindow

/-! The physical iteration retains its fine-shell invariant when it uses
the adaptively priced sample selected from the two input laws. -/

open Finset
open scoped BigOperators Pointwise
namespace R3.AdaptiveWindowTransfer
open RealShiftLaw PhysicalChart WeightedWindow AdditivePath AdaptiveEntropy
variable {n : ℕ} [NeZero n]

/-- Prices use the logarithmic support sizes of the actual additive enlargements and the
entropies of the original, possibly weighted, source and receiver. Only the terminal
Bohr window enters the translated hit. -/
theorem fine_transfer (S : Frame n) (protection : DensePhysical.Protected S)
    (u q : Law (ZMod n)) (V W H : Finset (ZMod n)) (su : Supported u V) (sq : Supported q W)
    {e P Q : ℝ} (he : 0<e) (he1 : e≤1) (hP : 0≤P) (hQ : 0<Q)
    (b : ℕ) (large : cutoff (alg u H) e ≤ 2^b)
    (source : Real.log ((reach S.window V (2*2^b+1)).card:ℝ)-entropy u.val ≤ Q)
    (receiver : Real.log ((reach S.window W (3*2^b)).card:ℝ)-entropy q.val ≤ P) :
    ∃ B : Frame n, FinePhysicalShell.Fine B ∧ B.rank≤S.rank+fee b P Q e ∧ B.window⊆S.window ∧
      B.radius=min (S.radius/(PhaseFrame.divisor S.rank (fee b P Q e) (tolerance e):ℝ))
        (PhaseFrame.newRadius (tolerance e) (fee b P Q e))/2 ∧
      ∃ z, (∑ y∈H, (u.smooth q).val y)-2*e ≤
        ∑ y∈H, (((u.smooth q).smooth (uniform B.window B.window_nonempty)).val (y-z)) := by
  let a := uniform S.window S.window_nonempty
  let m := batch P e
  obtain ⟨p,q',hist,hp,hq,info,loss⟩ := priced_posterior a u q
    (uniform_supported S.window S.window_nonempty) su sq (EntropyLevel.marked H)
    (fun y => by by_cases hy : y∈H <;> simp [EntropyLevel.marked,hy]) b m
    (Nat.succ_pos _) hQ hP source receiver
  let K := displacement a p (2^b*m)
  have retained : (∑ y∈H,(u.smooth q).val y)-e ≤
      hit p (iterateLaw q' K (2^b)) (EntropyLevel.marked H) := by
    rw [hit_mass u q] at loss
    have h := abs_le.mp (loss.trans (batch_loss hP he))
    linarith only [h.1]
  obtain ⟨B,prot,rank,sub,rad,z,hz⟩ := fine_from_stopped S protection (fee b P Q e)
    u q p q' hist K H (2^b) hp hq he he1 large retained
    (fun F hF hR => riesz_dimension S p _ info F hF hR)
  exact ⟨B,prot,rank,sub,rad,z,by linarith only [hz]⟩

end R3.AdaptiveWindowTransfer
