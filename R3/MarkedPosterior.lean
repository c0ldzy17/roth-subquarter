import R3.EntropyCompression
import R3.Posterior
import R3.BohrSmoothing

/-! # A physical posterior on entropy-selected marks

The hit probability is measured using the actual uniform summands. The batch
size, repetitions, spectral dimension and retained hit all use the same
posterior. No transfer or stopping certificate is assumed.
-/
open Finset
open scoped Pointwise
namespace R3.EntropyLevel
open R3.AdaptiveEntropy R3.AdditivePath
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def marked (H : Finset G) (x : G) : ℝ := if x ∈ H then 1 else 0

/-- Integration against a smoothed distribution in the order used by the
posterior's observable signal. -/
theorem conv_mark (p q : G → ℝ) (H : Finset G) :
    (∑ x ∈ H, convMass p q x) = ∑ i, q i * ∑ b, p b * marked H (i+b) := by
  classical
  have expand : (∑ x ∈ H, convMass p q x) = ∑ x, convMass p q x * marked H x := by
    simp [marked]
  rw [expand]
  simp_rw [convMass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun x => q i * p (x-i) * marked H x), mul_sum]
  apply sum_congr rfl
  intro b _
  simp [add_comm, mul_assoc]

omit [AddCommGroup G] in
theorem uniform_expect (A : Finset G) (g : G → ℝ) :
    (∑ x, R3.Bohr.uniform A x * g x) = Posterior.average A g := by
  classical
  simp [Bohr.uniform, Posterior.average, div_eq_mul_inv, sum_mul, mul_comm]

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem uniform_nonneg (A : Finset G) (x : G) : 0 ≤ R3.Bohr.uniform A x := by
  classical
  simp only [Bohr.uniform]
  split <;> positivity

theorem uniform_mark (M B H : Finset G) :
    (∑ x ∈ H, convMass (Bohr.uniform B) (Bohr.uniform M) x) =
      Posterior.average M (signal B (marked H)) := by
  rw [conv_mark, uniform_expect]
  congr 1
  funext i
  rw [uniform_expect]
  unfold Posterior.average signal
  rw [sum_coe_sort B (fun x => marked H (i+x))]

/-- An upper bound on the squared root-hit error for k posterior steps,
before dividing by the number of samples. -/
noncomputable def walkPrice (S M : Finset G) (k : ℕ) : ℝ :=
  (108 + 64*Real.exp (1/2)) * (k:ℝ) *
    (1 + max 0 (Real.log (((M+k • (S-S)).card:ℝ)/M.card)))

private theorem half_of_sqrt {κ y e : ℝ} (hp : 0 < κ) (he : 0 ≤ e)
    (hrest : |Real.sqrt y - Real.sqrt κ| ≤ Real.sqrt e) (hsmall : e ≤ κ/16) :
    κ/2 ≤ y := by
  have he' : Real.sqrt e ≤ Real.sqrt κ / 4 := by
    have e2 := Real.sq_sqrt he
    have p2 := Real.sq_sqrt hp.le
    nlinarith [Real.sqrt_nonneg e, Real.sqrt_nonneg κ,
      sq_nonneg (Real.sqrt κ/4 + Real.sqrt e)]
  have gap := (abs_le.mp hrest).1
  have root : 3*Real.sqrt κ/4 ≤ Real.sqrt y := by linarith
  have sqrt_pos := Real.sqrt_pos.mpr hp
  have ypos : 0 < y := Real.sqrt_pos.mp (by linarith)
  nlinarith [Real.sq_sqrt ypos.le, Real.sq_sqrt hp.le,
    mul_nonneg (by linarith : 0 ≤ Real.sqrt y - 3*Real.sqrt κ/4)
      (by positivity : 0 ≤ Real.sqrt y + 3*Real.sqrt κ/4)]

/-- A computed sample count retains at least half the hit. Unlike an
absolute-error conversion, the number of samples is inverse-linear in the
starting mass. -/
theorem actual_half_hit (S B M H : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (hM : M.Nonempty) (k : ℕ) (hk : 0 < k) {κ : ℝ}
    (hκ : κ = ∑ x ∈ H, convMass (Bohr.uniform B) (Bohr.uniform M) x) (hp : 0 < κ) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ)*κ ≤ 16*walkPrice S M k + κ ∧
      κ/2 ≤ Posterior.average M (Posterior.smooth S B m k (signal B (marked H))) := by
  have eq := hκ.trans (uniform_mark M B H)
  let C := walkPrice S M k
  have cpos : 0 < C := by
    dsimp [C,walkPrice]
    have v : 0 ≤ max 0 (Real.log (((M+k • (S-S)).card:ℝ)/M.card)) := le_max_left _ _
    positivity
  let m := ⌈16*C/κ⌉₊
  have mpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have mr : 0 < (m:ℝ) := by exact_mod_cast mpos
  have lo : 16*C/κ ≤ (m:ℝ) := Nat.le_ceil _
  have hi : (m:ℝ) < 16*C/κ + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨m,mpos,?_,?_⟩
  · have h := mul_lt_mul_of_pos_right hi hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
    exact h.le
  · have hmark x : marked H x ∈ Set.Icc (0:ℝ) 1 := by
      by_cases h : x ∈ H <;> simp [marked,h]
    have h := (Posterior.averaging S B M hS hB hM m k mpos hk (marked H) hmark).2
    rw [←eq] at h
    let E := Real.log (((M+k • (S-S)).card:ℝ)/M.card)
    have ec : (108+64*Real.exp (1/2))*(k:ℝ)/m*(1+E) ≤ C/m := by
      dsimp [C,walkPrice,E]
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ mr.le
      exact mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right 0 _) 1) (by positivity)
    have hsmall : C / (m:ℝ) ≤ κ/16 := by
      rw [div_le_iff₀ mr]
      have hmul := (div_le_iff₀ hp).1 lo
      nlinarith
    apply half_of_sqrt hp (div_nonneg cpos.le mr.le) _ hsmall
    exact h.trans (Real.sqrt_le_sqrt ec)

end R3.EntropyLevel
