import R3.AdaptiveEntropy

/-! # Actual posterior averaging with arbitrary real finite noise laws -/
open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace R3.AdaptiveEntropy
variable {X S Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype S] [Fintype Y] [Fintype Z]

/-- Hoeffding's bound for a normalized finite real mass vector. -/
theorem weighted_hoeffding (p : Y→ℝ) (hp : ∀ y, 0≤p y) (hpn : ∑ y,p y=1)
    (v : Y→ℝ) (hv : ∀ y, v y∈Set.Icc 0 1) (t : ℝ) :
    (∑ y,p y*Real.exp (t*(v y-∑ z,p z*v z))) ≤ Real.exp (t^2/8) := by
  let : MeasurableSpace Y := ⊤
  let P := PMF.ofFintype (fun y=>ENNReal.ofReal (p y)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun y _=>hp y),hpn,ENNReal.ofReal_one])
  let μ := P.toMeasure
  have integr (f : Y→ℝ) : ∫ y,f y ∂μ=∑ y,p y*f y := by
    rw [show μ=P.toMeasure from rfl,PMF.integral_eq_sum]
    simp [P,PMF.ofFintype_apply,ENNReal.toReal_ofReal (hp _),smul_eq_mul]
  have hm : AEMeasurable v μ := (measurable_of_countable v).aemeasurable
  have h := (hasSubgaussianMGF_of_mem_Icc (μ:=μ) hm (Filter.Eventually.of_forall hv)).mgf_le t
  simp only [mgf,integr] at h
  convert h using 2
  norm_num
  ring

/-- Given the hidden state, the observed mark has law ell. The endpoint is
resampled independently from its posterior given that same mark. -/
noncomputable def jointEdge (ell : X→Z→ℝ) (i j : X) (z : Z) : ℝ :=
  ell i z * ell j z / ∑ x,ell x z

omit [DecidableEq X] [Fintype Z] in
theorem edge_sum (ell : X→Z→ℝ) (h : ∀ i z,0≤ell i z) (i : X) (z : Z) :
    ∑ j,jointEdge ell i j z=ell i z := by
  simp only [jointEdge,←sum_div,←mul_sum]
  by_cases he : ∑ j,ell j z=0
  · have hle := single_le_sum (fun j _=>h j z) (mem_univ i)
    have hz : ell i z=0 := by linarith [h i z]
    simp [he,hz]
  · field_simp

/-- A possibly state-dependent anchor and m independent state-dependent
real noise laws, as an explicit posterior experiment. In the additive
application take anc i s=σ(s−i) and emit i y=ν(y−i). -/
noncomputable def tupleLikelihood (anc : X→S→ℝ) (emit : X→Y→ℝ) (m : ℕ)
    (i : X) (z : S × (Fin m→Y)) : ℝ :=
  anc i z.1 * ∏ j,emit i (z.2 j)

theorem real_weighted_path (anc : X→S→ℝ) (emit : X→Y→ℝ)
    (ha : ∀ i s, 0≤anc i s) (han : ∀ i, ∑ s,anc i s=1)
    (he : ∀ i y, 0≤emit i y) (hen : ∀ i, ∑ y,emit i y=1)
    (m k : ℕ) (hm : 0<m) (hk : 0<k) (v : Y→ℝ) (hv : ∀ y, v y∈Set.Icc 0 1)
    (p : X→ℝ) (hp : ∀ i, 0≤p i) (hpn : ∑ i,p i=1) :
    let w := jointEdge (tupleLikelihood anc emit m)
    let b := fun i=> ∑ y,emit i y*v y
    let q := fun j=> ∑ i,p i*((Reversible.step w)^k) i j
    ((∑ j,q j*b j)-∑ i,p i*b i)^2 ≤ ((k:ℝ)/m)*(entropy q-entropy p) := by
  classical
  let ell := tupleLikelihood anc emit m
  let w := jointEdge ell
  let b := fun i=> ∑ y,emit i y*v y
  let u := fun (z : S × (Fin m→Y)) => (∑ j,v (z.2 j))/m
  have hl (i : X) (z : S × (Fin m→Y)) : 0≤ell i z :=
    mul_nonneg (ha _ _) (prod_nonneg fun j _ => he _ _)
  have hw (i j : X) (z) : 0≤w i j z :=
    div_nonneg (mul_nonneg (hl _ _) (hl _ _)) (sum_nonneg fun x _=>hl _ _)
  have hs (i j : X) (z) : w i j z=w j i z := by simp only [w,jointEdge,mul_comm (ell i z)]
  have hr (i : X) : ∑ j,Reversible.step w i j=1 := by
    change ∑ j,(∑ z,jointEdge ell i j z)=1
    rw [sum_comm]
    simp_rw [edge_sum ell hl]
    unfold ell tupleLikelihood
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,←Fintype.sum_pow,hen,one_pow,mul_one,han]
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hobs (t : ℝ) (i : X) : ∑ j,Reversible.errorStep w b u t i j ≤ Real.exp (t^2/(8*m)) := by
    unfold Reversible.errorStep
    rw [sum_comm]
    simp_rw [←sum_mul,show (fun j z=>w i j z)=(fun j z=>jointEdge ell i j z) from rfl,edge_sum ell hl]
    have fac (x : Fin m→Y) : Real.exp (t*((∑ j,v (x j))/m-b i)) =
        ∏ j, Real.exp ((t/m)*(v (x j)-b i)) := by
      rw [←Real.exp_sum]
      congr 1
      simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      field_simp
    dsimp [ell,tupleLikelihood,u]
    rw [Fintype.sum_prod_type]
    simp_rw [fac,mul_assoc,←prod_mul_distrib,←Finset.mul_sum]
    have fact := Fintype.sum_pow (fun y=>emit i y*Real.exp ((t/m)*(v y-b i))) m
    rw [←fact,←Finset.sum_mul,han,one_mul]
    have u1 := weighted_hoeffding (emit i) (he i) (hen i) v hv (t/m)
    have u2 := pow_le_pow_left₀ (sum_nonneg fun y _=>mul_nonneg (he i y) (Real.exp_pos _).le) u1 m
    refine u2.trans_eq ?_
    rw [←Real.exp_nat_mul]
    congr 1
    field_simp
  exact weighted_path w hw hs hr b u (by exact_mod_cast hm) hobs k hk p hp hpn

end R3.AdaptiveEntropy
