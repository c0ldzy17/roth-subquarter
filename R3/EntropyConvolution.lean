import R3.PredictiveEntropy

/-! # Entropy dissipation under convolution on a finite abelian group -/
open Finset
open scoped BigOperators
namespace R3.AdaptiveEntropy

noncomputable def relTerm (p q : ℝ) : ℝ := p*(Real.log p-Real.log q)

private theorem logsum {I : Type*} [Fintype I] (a b : I→ℝ) (ha : ∀ i,0≤a i)
    (hb : ∀ i,0≤b i) (hac : ∀ i,0<a i→0<b i) :
    relTerm (∑ i,a i) (∑ i,b i) ≤ ∑ i,relTerm (a i) (b i) := by
  let A := ∑ i,a i
  let B := ∑ i,b i
  have hA : 0≤A := sum_nonneg fun i _=>ha i
  have hB : 0≤B := sum_nonneg fun i _=>hb i
  by_cases hAz : A=0
  · have zero (i) : a i=0 := by
      have hh : a i≤A := single_le_sum (fun j _=>ha j) (mem_univ i)
      linarith [ha i]
    simp [zero,relTerm]
  have hAp := lt_of_le_of_ne hA (Ne.symm hAz)
  have hBz : B≠0 := by
    intro ex
    have bz (i) : b i=0 := le_antisymm
      ((single_le_sum (fun j _=>hb j) (mem_univ i)).trans_eq ex) (hb i)
    have az (i) : a i=0 := by
      by_contra h
      simpa [bz] using hac i (lt_of_le_of_ne (ha i) (Ne.symm h))
    exact hAz (by simp [A,az])
  have hBp := lt_of_le_of_ne hB (Ne.symm hBz)
  let P := fun i=>a i/A
  let Q := fun i=>b i/B
  have hnP : ∑ i,P i=1 := by dsimp [P]; rw [←sum_div]; exact div_self hAz
  have hnQ : ∑ i,Q i=1 := by dsimp [Q]; rw [←sum_div]; exact div_self hBz
  have h := entropy_cross P Q (fun i=>div_nonneg (ha i) hA) (fun i=>div_nonneg (hb i) hB)
    hnP hnQ (fun i hh=>div_pos (hac i ((div_pos_iff_of_pos_right hAp).1 hh)) hBp)
  have hj : 0≤∑ i,P i*(Real.log (P i)-Real.log (Q i)) := by
    simp only [mul_sub,sum_sub_distrib]
    unfold entropy at h
    linarith
  have hJ := mul_nonneg hA hj
  rw [mul_sum] at hJ
  have pid (i) : A*(P i*(Real.log (P i)-Real.log (Q i))) =
      relTerm (a i) (b i) - a i*(Real.log A-Real.log B) := by
    by_cases hi : a i=0
    · simp [P,hi,relTerm]
    have bi := (hac i (lt_of_le_of_ne (ha i) (Ne.symm hi))).ne'
    dsimp [P,Q,relTerm]
    rw [Real.log_div hi hAz,Real.log_div bi hBz]
    field_simp
    ring
  simp_rw [pid] at hJ
  rw [sum_sub_distrib,←sum_mul] at hJ
  change A*(Real.log A-Real.log B) ≤ _
  linarith

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def convMass (f k : G→ℝ) (x : G) : ℝ := ∑ t,k t*f (x-t)

private theorem sumshift (f : G→ℝ) (t : G) : (∑ x,f (x-t))=∑ x,f x := by
  simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-t)) f

theorem conv_nonneg (f k : G→ℝ) (hf : ∀ i,0≤f i) (hk : ∀ i,0≤k i) (x : G) :
    0≤convMass f k x := sum_nonneg fun t _=>mul_nonneg (hk t) (hf _)

theorem conv_normalized (f k : G→ℝ) (hf : ∑ i,f i=1) (hk : ∑ i,k i=1) :
    ∑ x,convMass f k x=1 := by
  unfold convMass
  rw [sum_comm]
  simp_rw [←mul_sum,sumshift,hf,mul_one,hk]

private theorem scaleRel {a b t : ℝ} (ha : 0≤a) (_ht : 0≤t) (hac : 0<a→0<b) :
    relTerm (t*a) (t*b)=t*relTerm a b := by
  by_cases hz : t=0
  · simp [hz,relTerm]
  by_cases hza : a=0
  · simp [hza,relTerm]
  have hb := (hac (lt_of_le_of_ne ha (Ne.symm hza))).ne'
  simp only [relTerm,Real.log_mul hz hza,Real.log_mul hz hb]
  ring

/-- Finite data processing for a common additive noise channel. -/
theorem convolution_DPI (p q k : G→ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i)
    (hk : ∀ i,0≤k i) (hkn : ∑ i,k i=1) (hac : ∀ i,0<p i→0<q i) :
    (∑ x,relTerm (convMass p k x) (convMass q k x)) ≤ ∑ x,relTerm (p x) (q x) := by
  have one (x : G) : relTerm (convMass p k x) (convMass q k x)
      ≤ ∑ t,k t*relTerm (p (x-t)) (q (x-t)) := by
    have h := logsum (fun t=>k t*p (x-t)) (fun t=>k t*q (x-t))
      (fun t=>mul_nonneg (hk _) (hp _)) (fun t=>mul_nonneg (hk _) (hq _)) (fun t hh=>by
        rcases (mul_pos_iff.mp hh) with hh|hh
        · exact mul_pos hh.1 (hac _ hh.2)
        · linarith [hk t])
    unfold convMass
    simpa only [scaleRel (hp _) (hk _) (hac _)] using h
  apply (sum_le_sum (fun x (_ : x∈(univ : Finset G))=>one x)).trans_eq
  rw [sum_comm]
  have hh t : (∑ x,k t*relTerm (p (x-t)) (q (x-t)))=k t*∑ x,relTerm (p x) (q x) := by
    rw [←mul_sum]
    exact congrArg (fun r=>k t*r) (sumshift (fun v=>relTerm (p v) (q v)) t)
  simp_rw [hh,←sum_mul,hkn,one_mul]

/-- Entropy growth is the mean KL divergence between the translated law
and its convolution. This identity also holds for zero weights. -/
theorem entropy_gain (p k : G→ℝ) (hkn : ∑ t,k t=1) :
    entropy (convMass p k)-entropy p=∑ t,k t*(∑ x,relTerm (p (x-t)) (convMass p k x)) := by
  unfold entropy relTerm
  simp_rw [mul_sub,sum_sub_distrib]
  have sh t : (∑ x,p (x-t)*Real.log (p (x-t)))=∑ x,p x*Real.log (p x) :=
    sumshift (fun v=>p v*Real.log (p v)) t
  simp_rw [sh,mul_sub,sum_sub_distrib,←sum_mul,hkn,one_mul]
  have eq : (∑ t,k t*(∑ x,p (x-t)*Real.log (convMass p k x))) =
      ∑ x,convMass p k x*Real.log (convMass p k x) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    unfold convMass
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    ring
  rw [eq]
  ring

/-- Smoothing by k twice gains at most twice the first entropy increase. -/
theorem diminishing (p k : G→ℝ) (hp : ∀ i,0≤p i) (hk : ∀ i,0≤k i) (hkn : ∑ t,k t=1) :
    entropy (convMass (convMass p k) k)-entropy (convMass p k) ≤
      entropy (convMass p k)-entropy p := by
  rw [entropy_gain (convMass p k) k hkn,entropy_gain p k hkn]
  apply sum_le_sum
  intro t _
  by_cases h : k t=0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (hk t)
  have hac (x : G) (hx : 0<p (x-t)) : 0<convMass p k x :=
    (mul_pos (lt_of_le_of_ne (hk t) (Ne.symm h)) hx).trans_le
      (single_le_sum (fun s _=>mul_nonneg (hk s) (hp (x-s))) (mem_univ t))
  have hi := convolution_DPI (fun x=>p (x-t)) (convMass p k) k (fun x=>hp _)
    (conv_nonneg p k hp hk) hk hkn hac
  have eq (x : G) : convMass (fun v=>p (v-t)) k x=convMass p k (x-t) := by
    unfold convMass
    apply sum_congr rfl
    intro a _
    rw [sub_right_comm]
  simpa only [eq] using hi

end R3.AdaptiveEntropy
