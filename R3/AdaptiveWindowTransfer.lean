import R3.PhysicalSpectrumFee
import R3.StoppedWindow

/-! Quantitative finite transfer of a hit on a set to a genuine protected Bohr subframe. -/
open Finset
open scoped BigOperators Pointwise
namespace R3.AdaptiveWindowTransfer
open RealShiftLaw PhysicalChart WeightedWindow AdditivePath AdaptiveEntropy
variable {n : ℕ} [NeZero n]

noncomputable def batch (P e : ℝ) : ℕ := ⌈9*P/e^2⌉₊+1
noncomputable def fee (b : ℕ) (P Q e : ℝ) : ℕ :=
  spectrumRank (((b:ℝ)+1)*(batch P e)*Q)

theorem batch_loss {P e : ℝ} (hP : 0≤P) (he : 0<e) :
    3*Real.sqrt (P/(batch P e:ℝ)) ≤ e := by
  have hb : (0:ℝ) < (batch P e : ℕ) := by exact_mod_cast Nat.succ_pos _
  have h := Nat.le_ceil (9*P/e^2)
  have h' : 9*P/e^2 ≤ (batch P e:ℝ) := by unfold batch; push_cast; linarith
  have h' := (div_le_iff₀ (sq_pos_of_pos he)).mp h'
  apply le_of_sq_le_sq _ he.le
  rw [mul_pow,Real.sq_sqrt (div_nonneg hP hb.le)]
  rw [←mul_div_assoc, div_le_iff₀ hb]
  nlinarith only [h']

theorem fee_le (b : ℕ) {P Q e : ℝ} (hP : 0≤P) (hQ : 0≤Q) (he : 0<e) :
    (fee b P Q e:ℝ) ≤ 16*(((b:ℝ)+1)*(2+9*P/e^2)*Q + Real.log 4)+1 := by
  apply (spectrumRank_le (by positivity)).trans
  have hb : (batch P e:ℝ) ≤ 2+9*P/e^2 := by
    unfold batch
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 9*P/e^2)]
  gcongr

theorem hit_mass (u q : Law (ZMod n)) (H : Finset (ZMod n)) :
    hit u q (EntropyLevel.marked H) = ∑ x∈H, (u.smooth q).val x := by
  simp [hit,EntropyLevel.marked,smooth_val]

/-- Prices use the logarithmic support sizes of the actual additive enlargements and the
entropies of the original, possibly weighted, source and receiver. Only the terminal
Bohr window enters the translated hit. -/
theorem transfer (S : Frame n) (protection : DensePhysical.Protected S)
    (u q : Law (ZMod n)) (V W H : Finset (ZMod n)) (su : Supported u V) (sq : Supported q W)
    {e P Q : ℝ} (he : 0<e) (he1 : e≤1) (hP : 0≤P) (hQ : 0<Q)
    (b : ℕ) (large : cutoff (alg u H) e ≤ 2^b)
    (source : Real.log ((reach S.window V (2*2^b+1)).card:ℝ)-entropy u.val ≤ Q)
    (receiver : Real.log ((reach S.window W (3*2^b)).card:ℝ)-entropy q.val ≤ P) :
    ∃ B : Frame n, DensePhysical.Protected B ∧ B.rank≤S.rank+fee b P Q e ∧ B.window⊆S.window ∧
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
  obtain ⟨B,prot,rank,sub,rad,z,hz⟩ := from_stopped S protection (fee b P Q e)
    u q p q' hist K H (2^b) hp hq he he1 large retained
    (fun F hF hR => riesz_dimension S p _ info F hF hR)
  exact ⟨B,prot,rank,sub,rad,z,by linarith only [hz]⟩

end R3.AdaptiveWindowTransfer
