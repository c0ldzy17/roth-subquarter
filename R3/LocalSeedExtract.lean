import R3.LocalSiftTable

/-! Extract one genuine subset of the selected sampling chart from a local
positive moment. All size costs involve the base and sampling windows. -/

open scoped BigOperators
open Finset R3.RichExtraction R3.Unbalancing R3.FirstCompanionExtract R3.MixedMoment R3.LocalSiftTable

namespace R3.LocalSeedExtract

private theorem ratio_from_high {X : Type*} [Fintype X] (w F : X → ℝ)
    (hw : ∀ x,0≤w x) (hF : ∀ x,0≤F x) (hm : ∑ x,w x=1) {p : ℕ} (hp : 0<p)
    (high : (11/10:ℝ)^p ≤ moment w F p) :
    (11/10:ℝ)*moment w F p ≤ moment w F (p+1) := by
  have live : ∃ x,0<w x ∧ 0<F x := by
    by_contra! no
    have zero : moment w F p=0 := by
      apply sum_eq_zero
      intro x _
      by_cases h : 0<w x
      · rw [le_antisymm (no x h) (hF x),zero_pow hp.ne',mul_zero]
      · rw [le_antisymm (le_of_not_gt h) (hw x),zero_mul]
    rw [zero] at high
    exact (not_le_of_gt (by positivity)) high
  have pos := moment_pos w F hw hF live
  have bound := secant_le_slope w F hw hF live hm p
  have logh := Real.log_le_log (by positivity : 0<(11/10:ℝ)^p) high
  rw [Real.log_pow] at logh
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hs := (mul_le_mul_iff_of_pos_left hp').mp (logh.trans bound)
  apply (le_div_iff₀ (pos p)).mp
  apply (Real.log_le_log_iff (by norm_num) (div_pos (pos (p+1)) (pos p))).mp
  rw [Real.log_div (pos (p+1)).ne' (pos p).ne']
  exact hs

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem extract {A C : Finset G} (hA : A.Nonempty) (hC : C.Nonempty)
    {W : ℝ} (hW : 0<W) {p : ℕ} (hp : 0<p)
    (high : (11/10:ℝ)^p ≤ moment (autocorr (law C)) (signal W A) p) :
    ∃ v : Fin p → G, (fiber A C v).Nonempty ∧
      (C.card:ℝ)*((A.card:ℝ)/W)^(p+1)/32 ≤ (fiber A C v).card ∧
      (17/16:ℝ)*((fiber A C v).card:ℝ)^2 ≤ rawScore (fiber A C v) (signal W A) := by
  classical
  let n := (C.card:ℝ)
  let s := (A.card:ℝ)
  let w := (W/s^2)^p/n^2
  let U := W/s
  let T := n*(s/W)^(p+1)/32
  let K (v : Fin p → G) : ℝ := (fiber A C v).card
  let J (v : Fin p → G) := rawScore (fiber A C v) (signal W A)
  let M (i : ℕ) := moment (autocorr (law C)) (signal W A) i
  have hn : 0<n := Nat.cast_pos.mpr hC.card_pos
  have hs : 0<s := Nat.cast_pos.mpr hA.card_pos
  have hw : 0<w := by dsimp [w]; positivity
  have hU : 0<U := div_pos hW hs
  have hT : 0<T := by dsimp [T]; positivity
  have hK (v : Fin p → G) : 0≤K v := Nat.cast_nonneg _
  have mass : w*(∑ v,K v^2)=M p := by
    simpa only [K,M,w,n,s,moment,mul_one,rawScore_ones] using
      normalized_score W A C p (fun _=>1)
  have energy : w*(∑ v,J v)=M (p+1) := by
    simpa only [J,M,w,n,s,moment,pow_succ,mul_assoc] using normalized_score W A C p (signal W A)
  have total : ∑ v,K v=n*s^p := fiber_mass_sum A C p
  have cancel : (W/s^2)^p*(s/W)^p*s^p=1 := by
    rw [←mul_pow,←mul_pow,show W/s^2*(s/W)*s=1 by field_simp]
    simp
  have fee : w*(U*T*(n*s^p))=1/32 := by
    dsimp [w,U,T]
    rw [pow_succ]
    calc
      _ = ((W/s^2)^p*(s/W)^p*s^p)/32 := by
        field_simp [hn.ne',hs.ne',hW.ne']; ring_nf; field_simp [hW.ne']
      _ = _ := by rw [cancel]
  have basis : (1:ℝ)≤M p := (one_le_pow₀ (by norm_num : (1:ℝ)≤11/10)).trans high
  by_contra! bad
  have bound (v : Fin p → G) : J v≤(17/16:ℝ)*(K v)^2+(U*T)*K v := by
    by_cases ht : T≤K v
    · have hk : 0<K v := hT.trans_le ht
      have ne : (fiber A C v).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hk)
      have less : J v<(17/16:ℝ)*K v^2 := bad v ne ht
      linarith [mul_nonneg (mul_pos hU hT).le (hK v)]
    · have cap : J v≤U*K v^2 := rawScore_le _ _ (signal_cap hW.le hA)
      have cost := mul_le_mul_of_nonneg_left (le_of_not_ge ht) (mul_nonneg hU.le (hK v))
      nlinarith [sq_nonneg (K v)]
  have sumBound := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => bound v)
  rw [sum_add_distrib, ←mul_sum, ←mul_sum,total] at sumBound
  have weighted := mul_le_mul_of_nonneg_left sumBound hw.le
  have combined : M (p+1)≤(17/16)*M p+1/32 := calc
    _ = w*(∑ v,J v) := energy.symm
    _ ≤ _ := weighted
    _ = _ := by rw [mul_add, ←mul_assoc,mul_comm w (17/16),mul_assoc,mass,fee]
  have lower := ratio_from_high (autocorr (law C)) (signal W A) (weight_nonneg C)
    (signal_nonneg hW.le A) (weight_mass hC) hp high
  change (11/10:ℝ)*M p≤M (p+1) at lower
  linarith

theorem energy_score {A I : Finset G} (hA : A.Nonempty) (hI : I.Nonempty) (W : ℝ) :
    W*(∑ z,(conv (law I) (law A) z)^2) = rawScore I (signal W A)/(I.card:ℝ)^2 := by
  have hn : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos (α:=G)
  have hi : (I.card:ℝ)≠0 := by exact_mod_cast hI.card_ne_zero
  have ha : (A.card:ℝ)≠0 := by exact_mod_cast hA.card_ne_zero
  have ratio (z : G) : signal W A z = (W/(Fintype.card G:ℝ))*MidpointSeed.differenceDensity A z := by
    unfold signal MidpointSeed.differenceDensity
    field_simp
  have old := energy_eq_score hI hA
  simp_rw [rawScore,ratio,←Finset.mul_sum]
  unfold rawScore at old
  calc
    _ = (W/(Fintype.card G:ℝ))*((Fintype.card G:ℝ)*(∑ z,(conv (law I) (law A) z)^2)) := by
      field_simp
    _ = _ := by rw [old]; ring

end R3.LocalSeedExtract
