import R3.LawTransport

/-! # A protected, dimension-priced physical sampler at a selected posterior

The input retains a marked event under actual real probability laws. The
output is one translate of the same mark for the original source and
receiver, after adding only the uniform law of the constructed Bohr frame.
-/
open Finset
namespace R3.WeightedWindow
open RealShiftLaw (Law)
open PhysicalChart (Frame)
open LawFourier
variable {n : ℕ} [NeZero n]

noncomputable def alg (u : Law (ZMod n)) (H : Finset (ZMod n)) : ℝ :=
  ∑ r, ‖EntropyLevel.coefficients (fun z => (forward u (EntropyLevel.marked H) z:ℂ)) r‖

noncomputable def tolerance (e : ℝ) : ℝ := e/(64*(1+Real.pi))

noncomputable def cutoff (A e : ℝ) : ℕ := EntropyLevel.horizon e (32*max 1 A)

/-- The terminal smoothing length is chosen from the original source
signal only, independently of the receiver and previous smoothing laws. -/
theorem cutoff_spec {A e : ℝ} (he : 0 < e) (h1 : e ≤ 1) :
    0 < cutoff A e ∧
    ((cutoff A e : ℕ):ℝ) < 1+Real.log (64*max 1 A/e)/Real.log 2 ∧
    0 < tolerance e ∧ tolerance e ≤ 1 ∧
    ∀ k ≥ cutoff A e,
      let E := (1/2:ℝ)^k*A
      2*E+4*Real.pi*tolerance e*(1+E) ≤ e := by
  have big : e ≤ 32*max 1 A := by linarith [le_max_left (1:ℝ) A]
  have ⟨hk,hA,hsize⟩ := EntropyLevel.horizon_spec he big
  have nt : 0 < tolerance e := by dsimp [tolerance]; positivity
  have den : 0 < 64*(1+Real.pi) := by positivity
  have n1 : tolerance e ≤ 1 := (div_le_iff₀ den).2 (by linarith [Real.pi_pos])
  refine ⟨hk,?_,nt,n1,?_⟩
  · dsimp [cutoff]
    simpa only [←mul_assoc, show (2:ℝ)*32=64 by norm_num] using hsize
  · intro k kg
    have p2 : 0 < (2:ℝ)^k := by positivity
    have power : (2:ℝ)^(cutoff A e) ≤ 2^k := pow_le_pow_right₀ (by norm_num) kg
    have bound := hA.trans (mul_le_mul_of_nonneg_left power (by linarith : 0 ≤ e/2))
    have E : (1/2:ℝ)^k*A ≤ e/64 := by
      rw [one_div,inv_pow,← div_eq_inv_mul, div_le_iff₀ p2]
      nlinarith [le_max_right (1:ℝ) A]
    have small : 4*Real.pi*tolerance e ≤ e/16 := by
      dsimp [tolerance]
      rw [←mul_div_assoc,div_le_iff₀ den]
      nlinarith
    have upper : 1+(1/2:ℝ)^k*A ≤ 2 := by linarith
    have mult := mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 4*Real.pi*tolerance e)
    change 2*((1/2:ℝ)^k*A) + _ ≤ _
    linarith

theorem forward_mark_bounds (u : Law (ZMod n)) (H : Finset (ZMod n)) (x : ZMod n) :
    0 ≤ forward u (EntropyLevel.marked H) x ∧ forward u (EntropyLevel.marked H) x ≤ 1 := by
  have m (z : ZMod n) : 0 ≤ EntropyLevel.marked H z ∧ EntropyLevel.marked H z ≤ 1 := by
    by_cases h : z ∈ H <;> simp [EntropyLevel.marked,h]
  constructor
  · exact (forward_const u 0 x).symm.le.trans (forward_mono u (fun z => (m z).1) x)
  · exact (forward_mono u (fun z => (m z).2) x).trans_eq (forward_const u 1 x)

/-- The specific frequency, error tolerance, radius and rank used by the
returned frame refer to the stopping kernel K appearing in the input hit.
An arbitrary real law prior accounts for all preceding shifts. -/
theorem from_selected (S : Frame n) (protection : DensePhysical.Protected S) (R : ℕ)
    (u q prior K : Law (ZMod n)) (H : Finset (ZMod n)) (k : ℕ) {e h : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hk : cutoff (alg u H) e ≤ k)
    (retained : h ≤ forward (q.smooth prior) (steps K k (forward u (EntropyLevel.marked H))) 0)
    (dimension : ∀ F ⊆ (LawFourier.detected K).image EntropyLevel.frequency,
      PhaseFrame.rieszBound S.window F → F.card ≤ R) :
    ∃ V : Frame n, DensePhysical.Protected V ∧ V.rank ≤ S.rank+R ∧ V.window ⊆ S.window ∧
      V.radius = min (S.radius/(PhaseFrame.divisor S.rank R (tolerance e):ℝ))
        (PhaseFrame.newRadius (tolerance e) R)/2 ∧
      ∃ a, h-e ≤ ∑ y ∈ H, (((u.smooth q).smooth (RealShiftLaw.uniform V.window
        V.window_nonempty)).val (y-a)) := by
  obtain ⟨_,_,nt,nt1,cut⟩ := cutoff_spec (A := alg u H) he he1
  obtain ⟨raw,rank,inside,rad,phase⟩ := PhaseFrame.short_frame S protection R
    (LawFourier.detected K) nt dimension
  obtain ⟨V,vRank,vSub,vRad,vProt⟩ := DensePhysical.exists_half_radius_protected raw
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

end R3.WeightedWindow
