import R3.MixedMoment

/-! Selection under a mixture of finite product laws. Vanishing fibers retain
zero mass, so no full-support hypothesis on the inputs is necessary. -/

open scoped BigOperators
namespace R3.TupleSelection
variable {T I : Type*} [Fintype T] [Fintype I]

def rowMass (a : T → I → ℝ) (t : T) : ℝ := ∑ i, a t i

noncomputable def rowMean (a : T → I → ℝ) (F : I → ℝ) (t : T) : ℝ :=
  (∑ i, a t i * F i) / rowMass a t

omit [Fintype T] in
theorem rowMass_nonneg {a : T → I → ℝ} (ha : ∀ t i, 0 ≤ a t i) (t : T) :
    0 ≤ rowMass a t := Finset.sum_nonneg (fun i _ => ha t i)

omit [Fintype T] in
theorem rowMass_eq_zero {a : T → I → ℝ} (ha : ∀ t i, 0 ≤ a t i) {t : T}
    (hz : rowMass a t = 0) (i : I) : a t i = 0 := by
  have hh : a t i ≤ rowMass a t :=
    Finset.single_le_sum (fun j _ => ha t j) (Finset.mem_univ i)
  exact le_antisymm (hh.trans_eq hz) (ha t i)

omit [Fintype T] in
theorem cancel_rowMean {a : T → I → ℝ} (ha : ∀ t i, 0 ≤ a t i) (F : I → ℝ) (t : T) :
    rowMass a t * rowMean a F t = ∑ i, a t i * F i := by
  unfold rowMean
  by_cases hz : rowMass a t = 0
  · simp [hz, rowMass_eq_zero ha hz]
  · field_simp

omit [Fintype T] in
theorem second_rowMean {a : T → I → ℝ} (ha : ∀ t i, 0 ≤ a t i) (F : I → ℝ) (t : T) :
    rowMass a t * (rowMean a F t)^2 ≤ ∑ i, a t i * (F i)^2 := by
  by_cases hz : rowMass a t = 0
  · simp [hz, rowMass_eq_zero ha hz]
  · have hp := lt_of_le_of_ne (rowMass_nonneg ha t) (Ne.symm hz)
    apply (mul_le_mul_iff_of_pos_left hp).mp
    rw [← mul_assoc, ← sq, ← mul_pow, cancel_rowMean ha]
    exact R3.Sifting.weighted_square Finset.univ (a t) F (ha t)

/-- Raw form of the tangent sift. W, M and S are respectively the total tuple
weight and the first two tilted moment sums. The selected tuple has positive
mass, a large conditional mean and simultaneous bounds on its two costs. -/
theorem select {a : T → I → ℝ} (ha : ∀ t i, 0 ≤ a t i) (F : I → ℝ)
    (U V : T → ℝ) (hu : ∀ t, 0 ≤ U t) (hv : ∀ t, 0 ≤ V t)
    {W M S Cu Cv ε : ℝ} (hW : 0 < W) (hM : 0 < M) (hS : 0 < S)
    (hCu : 0 < Cu) (hCv : 0 < Cv) (hε : 0 < ε) (hε' : ε < 1)
    (tot : ∑ t, rowMass a t = W)
    (first : ∑ t, ∑ i, a t i * F i = M)
    (second : ∑ t, ∑ i, a t i * (F i)^2 ≤ S)
    (uCost : ∑ t, rowMass a t * U t ≤ Cu)
    (vCost : ∑ t, rowMass a t * V t ≤ Cv) :
    ∃ t, 0 < rowMass a t ∧ (1-ε)*(M/W) ≤ rowMean a F t ∧
      U t ≤ 4*S*Cu/(M^2*ε^2) ∧ V t ≤ 4*S*Cv/(M^2*ε^2) := by
  have normalized (f : T → ℝ) (C : ℝ) :
      (∑ t, (rowMass a t / W)*(f t*(W/C))) = (∑ t, rowMass a t * f t)/C := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    field_simp
  have learn : ∑ t, rowMass a t * rowMean a F t = M := by simpa only [cancel_rowMean ha] using first
  have fm := normalized (rowMean a F) M
  rw [learn, div_self hM.ne'] at fm
  have cm (f : T → ℝ) {C : ℝ} (hC : 0 < C) (hf : ∑ t, rowMass a t * f t ≤ C) :
      ∑ t, rowMass a t / W * (f t * (W/C)) ≤ 1 := by
    rw [normalized, div_le_one hC]
    exact hf
  have ss : ∑ t, rowMass a t / W * (rowMean a F t * (W/M))^2 ≤ S*W/M^2 := by
    calc
      _ = (∑ t, rowMass a t * (rowMean a F t)^2) * (W/M^2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        field_simp
      _ ≤ (∑ t, ∑ i, a t i * (F i)^2) * (W/M^2) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun t _ => second_rowMean ha F t)) (by positivity)
      _ ≤ S*W/M^2 := by
        convert mul_le_mul_of_nonneg_right second (by positivity : 0 ≤ W/M^2) using 1
        ring
  obtain ⟨t,ht,ut,vt⟩ := R3.Sifting.simultaneous_selection
    (fun t => rowMass a t / W) (fun t => rowMean a F t * (W/M))
    (fun t => U t*(W/Cu)) (fun t => V t*(W/Cv))
    (fun t => div_nonneg (rowMass_nonneg ha t) hW.le)
    (fun t => mul_nonneg (hu t) (by positivity))
    (fun t => mul_nonneg (hv t) (by positivity))
    (by rw [← Finset.sum_div, tot, div_self hW.ne']) fm
    (cm U hCu uCost) (cm V hCv vCost) (by positivity : 0 < S*W/M^2) hε hε'.le ss
  have hm : (1-ε)*(M/W) ≤ rowMean a F t := by
    have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ M/W)
    convert hh using 1
    field_simp
  have cost {c u : ℝ} (hc : 0 < c) (h : u*(W/c) ≤ 4*(S*W/M^2)/ε^2) :
      u ≤ 4*S*c/(M^2*ε^2) := by
    have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ c/W)
    convert hh using 1 <;> field_simp
  refine ⟨t,?_,hm,cost hCu ut,cost hCv vt⟩
  by_contra! h
  have hz := le_antisymm h (rowMass_nonneg ha t)
  have hmpos : 0 < (1-ε)*(M/W) := mul_pos (sub_pos.mpr hε') (div_pos hM hW)
  simp [rowMean,hz] at hm
  linarith

end R3.TupleSelection
