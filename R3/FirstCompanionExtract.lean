import R3.MidpointSeed
import R3.ProductSift

/-! The first sift on the full group selects an actual nonempty intersection
of translates of the original set. The proof tracks its exact cardinality. -/

open scoped BigOperators
open Finset R3.Unbalancing R3.LocalMomentTransfer R3.MidpointSeed R3.MixedMoment

namespace R3.FirstCompanionExtract
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- The common neighbours of the tuple v are actual elements of every translate. -/
def common (A : Finset G) {p : ℕ} (v : Fin p → G) : Finset G :=
  univ.filter (fun x => ∀ i, x+v i ∈ A)

theorem common_ind (A : Finset G) {p : ℕ} (v : Fin p → G) (x : G) :
    ind (common A v) x = ∏ i, ind A (x+v i) := by
  classical
  by_cases h : ∀ i, x+v i ∈ A
  · simp [ind,common,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [show ind (common A v) x=0 by simp [ind,common,h]]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind,hi])).symm

theorem sum_common (A : Finset G) (p : ℕ) :
    (∑ v : Fin p → G, ((common A v).card:ℝ)) = (Fintype.card G:ℝ) * (A.card:ℝ)^p := by
  have H := R3.ProductSift.all_fibers p (fun (x s : G) => ind A (x+s))
  have lhs (v : Fin p → G) :
      (∑ x, R3.ProductSift.fiber (fun x s => ind A (x+s)) v x) = (common A v).card := by
    simp only [R3.ProductSift.fiber, ← common_ind, mass_ind]
  have shift (x : G) : ∑ s, ind A (x+s) = A.card :=
    (Equiv.sum_comp (Equiv.addLeft x) (ind A)).trans (mass_ind A)
  simpa only [lhs,shift,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using H

/-- Sum of the test function over two independent elements of the selected fiber. -/
noncomputable def rawScore (I : Finset G) (F : G → ℝ) : ℝ :=
  ∑ x ∈ I, ∑ y ∈ I, F (x-y)

omit [Fintype G] [DecidableEq G] in
theorem rawScore_ones (I : Finset G) : rawScore I (fun _ => 1) = (I.card:ℝ)^2 := by
  simp [rawScore,sq]

omit [Fintype G] [DecidableEq G] in
theorem rawScore_le (I : Finset G) (F : G → ℝ) {U : ℝ} (cap : ∀ z, F z ≤ U) :
    rawScore I F ≤ U * (I.card:ℝ)^2 := by
  calc
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, U :=
      sum_le_sum (fun x _ => sum_le_sum (fun y _ => cap (x-y)))
    _ = _ := by simp [sq]; ring

/-- Exact common-neighbour tuple identity with an arbitrary difference test. -/
theorem score_sum (A : Finset G) (p : ℕ) (F : G → ℝ) :
    (∑ v : Fin p → G, rawScore (common A v) F) =
      (Fintype.card G:ℝ) * ∑ z, (autocorr (ind A) z)^p * F z := by
  classical
  let a := fun (x s : G) => ind A (x+s)
  have tilt := R3.Sifting.tuple_tilt p a a (fun x y => F (x-y))
  have row (v : Fin p → G) :
      (∑ x, ∑ y, F (x-y)*(∏ i, a x (v i))*(∏ i, a y (v i))) = rawScore (common A v) F := by
    change (∑ x, ∑ y, F (x-y)*(∏ i, ind A (x+v i))*(∏ i, ind A (y+v i))) = _
    simp_rw [← common_ind]
    simp [rawScore,ind, mul_ite, Finset.sum_ite_irrel]
  have factor (x y : G) : (∑ s, a x s * a y s) = autocorr (ind A) (x-y) :=
    (corr_as_gram (ind A) x y).symm
  simp_rw [row,factor] at tilt
  rw [tilt]
  have shift (x : G) :
      (∑ y, F (x-y)*(autocorr (ind A) (x-y))^p) = ∑ z, (autocorr (ind A) z)^p * F z := by
    have h : (∑ y, F (x-y)*(autocorr (ind A) (x-y))^p) =
        ∑ z, F z*(autocorr (ind A) z)^p :=
      Equiv.sum_comp (Equiv.subLeft x) (fun z => F z*(autocorr (ind A) z)^p)
    simp_rw [mul_comm (F _) _] at h ⊢
    exact h
  simp only [shift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem difference_cap {A : Finset G} (hA : A.Nonempty) (z : G) :
    differenceDensity A z ≤ (Fintype.card G:ℝ)/A.card := by
  have h : autocorr (ind A) z ≤ A.card := by
    rw [← mass_ind A]
    unfold autocorr
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ A <;> by_cases hz : x-z ∈ A <;> simp [ind,hx,hz]
  calc
    _ ≤ ((Fintype.card G:ℝ)/(A.card:ℝ)^2) * A.card :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      have ha : (A.card:ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
      field_simp

private theorem difference_zero {A : Finset G} (hA : A.Nonempty) :
    0 < differenceDensity A 0 := by
  have e : autocorr (ind A) 0 = A.card := by
    rw [← mass_ind A]
    unfold autocorr
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ A <;> simp [ind,hx]
  unfold differenceDensity
  rw [e]
  have hp : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  positivity

private theorem score_weighted {A : Finset G} (p : ℕ) (F : G → ℝ) :
    (((Fintype.card G:ℝ)/(A.card:ℝ)^2)^p/(Fintype.card G:ℝ)^2) *
        (∑ v : Fin p → G, rawScore (common A v) F) =
      ∑ z, ambientLaw z * (differenceDensity A z)^p * F z := by
  rw [score_sum]
  set n := (Fintype.card G : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := G)
  rw [← mul_assoc, Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [ambientLaw,differenceDensity,mul_pow]
  change (((n/(A.card:ℝ)^2)^p/n^2)*n)*_ =
    n⁻¹ * ((n/(A.card:ℝ)^2)^p * _) * _
  field_simp

private theorem score_ratio {A : Finset G} (hA : A.Nonempty) {p : ℕ} (hp : 0 < p)
    (high : (9/8:ℝ)^p ≤ moment ambientLaw (differenceDensity A) p) :
    (9/8:ℝ) * moment ambientLaw (differenceDensity A) p ≤
      moment ambientLaw (differenceDensity A) (p+1) := by
  have wp (z : G) : 0 < ambientLaw z := by unfold ambientLaw; positivity
  have live : ∃ z : G, 0 < ambientLaw z ∧ 0 < differenceDensity A z :=
    ⟨0,wp 0,difference_zero hA⟩
  have pos := moment_pos ambientLaw (differenceDensity A) (fun z => (wp z).le)
    (differenceDensity_nonneg A) live
  have bound := secant_le_slope ambientLaw (differenceDensity A) (fun z => (wp z).le)
    (differenceDensity_nonneg A) live mass_ambientLaw p
  have logh := Real.log_le_log (by positivity : 0 < (9/8:ℝ)^p) high
  rw [Real.log_pow] at logh
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hs := (mul_le_mul_iff_of_pos_left hp').mp (logh.trans bound)
  apply (le_div_iff₀ (pos p)).mp
  apply (Real.log_le_log_iff (by norm_num) (div_pos (pos (p+1)) (pos p))).mp
  rw [Real.log_div (pos (p+1)).ne' (pos p).ne']
  exact hs

/-- The selected tuple retains an actual common-neighbour set. Its normalized
average of the difference count is at least 17/16. All size constants are explicit. -/
theorem extract {A : Finset G} (hA : A.Nonempty) {p : ℕ} (hp : 0 < p)
    (high : (9/8:ℝ)^p ≤ moment ambientLaw (differenceDensity A) p) :
    ∃ v : Fin p → G, (common A v).Nonempty ∧
      (Fintype.card G:ℝ) * ((A.card:ℝ)/Fintype.card G)^(p+1)/32 ≤ (common A v).card ∧
      (17/16:ℝ)*((common A v).card:ℝ)^2 ≤ rawScore (common A v) (differenceDensity A) := by
  classical
  let n : ℝ := Fintype.card G
  let s : ℝ := A.card
  let w : ℝ := (n/s^2)^p/n^2
  let U : ℝ := n/s
  let T : ℝ := n*(s/n)^(p+1)/32
  let K (v : Fin p → G) : ℝ := (common A v).card
  let J (v : Fin p → G) := rawScore (common A v) (differenceDensity A)
  let M (i : ℕ) := moment ambientLaw (differenceDensity A) i
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := G)
  have hs : 0 < s := by dsimp [s]; exact_mod_cast hA.card_pos
  have hw : 0 < w := by dsimp [w]; positivity
  have hU : 0 < U := div_pos hn hs
  have hT : 0 < T := by dsimp [T]; positivity
  have hK (v : Fin p → G) : 0 ≤ K v := Nat.cast_nonneg _
  have mass : w * (∑ v, K v^2) = M p := by
    simpa only [K,M,w,n,s,moment,mul_one,rawScore_ones] using
      (score_weighted (A := A) p (fun _ => 1))
  have energy : w * (∑ v, J v) = M (p+1) := by
    simpa only [J,M,w,n,s,moment,pow_succ,mul_assoc] using
      score_weighted (A := A) p (differenceDensity A)
  have total : ∑ v, K v = n*s^p := sum_common A p
  have cancel : (n/s^2)^p*(s/n)^p*s^p = 1 := by
    rw [← mul_pow, ← mul_pow, show n/s^2*(s/n)*s=1 by field_simp]
    simp
  have fee : w * (U*T*(n*s^p)) = 1/32 := by
    dsimp [w,U,T]
    rw [pow_succ]
    calc
      _ = ((n/s^2)^p*(s/n)^p*s^p)/32 := by field_simp [hn.ne',hs.ne']; ring_nf; field_simp [hn.ne']
      _ = _ := by rw [cancel]
  have basis : (1:ℝ) ≤ M p :=
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9/8)).trans high
  by_contra! bad
  have bound (v : Fin p → G) : J v ≤ (17/16:ℝ)*(K v)^2 + (U*T)*K v := by
    by_cases ht : T ≤ K v
    · have hk : 0 < K v := hT.trans_le ht
      have ne : (common A v).Nonempty := Finset.card_pos.mp (by dsimp [K] at hk; exact_mod_cast hk)
      have less : J v < (17/16:ℝ)*K v^2 := bad v ne ht
      linarith [mul_nonneg (mul_pos hU hT).le (hK v)]
    · have cap : J v ≤ U*K v^2 := rawScore_le _ _ (difference_cap hA)
      have cost := mul_le_mul_of_nonneg_left (le_of_not_ge ht) (mul_nonneg hU.le (hK v))
      nlinarith [sq_nonneg (K v)]
  have sumBound := Finset.sum_le_sum (s := Finset.univ) (fun v _ => bound v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,total] at sumBound
  have weighted := mul_le_mul_of_nonneg_left sumBound hw.le
  have combined : M (p+1) ≤ (17/16)*M p + 1/32 := calc
    _ = w*(∑ v, J v) := energy.symm
    _ ≤ _ := weighted
    _ = _ := by rw [mul_add, ← mul_assoc, mul_comm w (17/16), mul_assoc, mass,fee]
  have lower := score_ratio hA hp high
  change (9/8:ℝ)*M p ≤ M (p+1) at lower
  linarith

open R3.RichExtraction

/-- A probability point mass on a finite set. -/
noncomputable def law (A : Finset G) (x : G) : ℝ := ind A x / A.card

private theorem conv_ind (I A : Finset G) (z : G) :
    conv (ind I) (ind A) z = ∑ x ∈ I, ind A (z-x) := by
  have term (x : G) : ind I x*ind A (z-x) = if x ∈ I then ind A (z-x) else 0 := by
    by_cases hx : x ∈ I <;> simp [ind,hx]
  unfold conv
  simp_rw [term]
  simp

private theorem score_as_square (I A : Finset G) :
    rawScore I (autocorr (ind A)) = ∑ z, (conv (ind I) (ind A) z)^2 := by
  symm
  simp_rw [conv_ind]
  calc
    _ = ∑ z, ∑ x ∈ I, ∑ y ∈ I, ind A (z-x)*ind A (z-y) := by
      apply sum_congr rfl
      intro z _
      rw [sq,Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ x ∈ I, ∑ y ∈ I, ∑ z, ind A (z-x)*ind A (z-y) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      have h := Equiv.sum_comp (Equiv.subRight y)
        (fun u => ind A u * ind A (u-(x-y)))
      simp only [autocorr]
      convert h using 1
      apply sum_congr rfl
      intro z _
      change ind A (z-x)*ind A (z-y) = ind A (z-y)*ind A ((z-y)-(x-y))
      rw [show z-y-(x-y)=z-x by abel,mul_comm]

private theorem conv_law (I A : Finset G) (z : G) :
    conv (law I) (law A) z = conv (ind I) (ind A) z / ((I.card:ℝ)*A.card) := by
  unfold conv law
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  ring

/-- The selected difference count is the actual quadratic convolution
energy of two independent uniform draws, in the same normalization. -/
theorem energy_eq_score {I A : Finset G} (hI : I.Nonempty) (hA : A.Nonempty) :
    (Fintype.card G:ℝ) * (∑ z, (conv (law I) (law A) z)^2) =
      rawScore I (differenceDensity A) / (I.card:ℝ)^2 := by
  have hi : (I.card:ℝ) ≠ 0 := by exact_mod_cast hI.card_pos.ne'
  have ha : (A.card:ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have factor : rawScore I (differenceDensity A) =
      ((Fintype.card G:ℝ)/(A.card:ℝ)^2) * rawScore I (autocorr (ind A)) := by
    simp only [rawScore,differenceDensity,Finset.mul_sum]
  rw [factor,score_as_square]
  simp_rw [conv_law,div_pow, ← Finset.sum_div]
  field_simp

/-- Complete first-sift alternative in the full ambient group. It makes no
hypothesis on an iteration, a smoothing law, a spectral gap, or a moment.
The companion is common A v and therefore a translate of a subset of A. -/
theorem initial_companion {A : Finset G} (hA : A.Nonempty) (hf : ThreeAPFree (A : Set G)) :
    (A.card:ℝ)^2 < 2*(Fintype.card G:ℝ) ∨
      ∃ v : Fin (16*halfOrder A) → G, (common A v).Nonempty ∧
        (Fintype.card G:ℝ)*((A.card:ℝ)/Fintype.card G)^(16*halfOrder A+1)/32 ≤ (common A v).card ∧
        (17/16:ℝ) ≤ (Fintype.card G:ℝ)*∑ z, (conv (law (common A v)) (law A) z)^2 := by
  by_cases small : (A.card:ℝ)^2 < 2*(Fintype.card G:ℝ)
  · exact Or.inl small
  · right
    have hm : 0 < 16*halfOrder A := by unfold halfOrder; omega
    obtain ⟨v,hi,hd,hscore⟩ := extract hA hm (initial_high_moment hA hf (le_of_not_gt small))
    refine ⟨v,hi,hd,?_⟩
    rw [energy_eq_score hi hA]
    have hi' : (0:ℝ) < (common A v).card := by exact_mod_cast hi.card_pos
    exact (le_div_iff₀ (sq_pos_of_pos hi')).mpr hscore

end R3.FirstCompanionExtract
