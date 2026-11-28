import R3.MarkedPosterior

/-! # A realized spectral price for an entropy-selected posterior

Both uniform summands and the anchor are given finite sets. The selected
batch size and the original sample chain determine a single law whose
marked-set mass, smoothed-source peak and detectable relative spectrum can
all be bounded. -/
open Finset Matrix
open scoped Pointwise
namespace R3.EntropyLevel
open R3.AdaptiveEntropy R3.AdditivePath
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem translated_power (S B : Finset G) (m k : ℕ) (i j g : G) :
    ((kernel S B m)^k) (i+g) (j+g) = ((kernel S B m)^k) i j := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [← Equiv.sum_comp (Equiv.addRight g)
      (fun x => ((kernel S B m)^k) (i+g) x * kernel S B m x (j+g))]
    simp only [Equiv.coe_addRight, ih, ShiftLaw.translated_kernel]

/-- Distribution of B plus an independent displacement of the actual walk. -/
noncomputable def walkSource (S B : Finset G) (m k : ℕ) : G → ℝ :=
  convMass (Bohr.uniform B) (fun d => ((kernel S B m)^k) 0 d)

theorem walkSource_normalized (S B : Finset G) (hS : S.Nonempty) (hB : B.Nonempty)
    (m k : ℕ) : ∑ x, walkSource S B m k x = 1 :=
  conv_normalized _ _ (Bohr.uniform_mass B hB) (kernel_power_rows S B hS hB m k 0)

theorem walkSource_nonneg (S B : Finset G) (m k : ℕ) (x : G) : 0 ≤ walkSource S B m k x :=
  conv_nonneg _ _ (uniform_nonneg B)
    (fun d => Reversible.pow_nonnegative _ (kernel_nonnegative S B m) k 0 d) x

omit [DecidableEq G] in
private theorem conv_test (p q v : G → ℝ) :
    (∑ x, convMass p q x * v x) = ∑ i, q i * ∑ b, p b * v (i+b) := by
  classical
  simp_rw [convMass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun x => q i * p (x-i) * v x), mul_sum]
  apply sum_congr rfl
  intro b _
  simp [add_comm, mul_assoc]

/-- The retained hit from posterior averaging is exactly the mass of a
convolution of the same new source with the unchanged receiver. -/
theorem post_mark (S B M H : Finset G) (m k : ℕ) :
    (∑ x ∈ H, convMass (walkSource S B m k) (Bohr.uniform M) x) =
      Posterior.average M (Posterior.smooth S B m k (signal B (marked H))) := by
  rw [conv_mark,uniform_expect]
  congr 1
  funext i
  rw [walkSource,conv_test]
  unfold Posterior.smooth
  rw [← Equiv.sum_comp (Equiv.addRight i)
    (fun j => ((kernel S B m)^k) i j * signal B (marked H) j)]
  apply sum_congr rfl
  intro d _
  change ((kernel S B m)^k) 0 d * _ = ((kernel S B m)^k) i (d+i) * _
  have shift : ((kernel S B m)^k) i (d+i) = ((kernel S B m)^k) 0 d := by
    simpa using translated_power S B m k 0 d i
  rw [shift,uniform_expect]
  congr 1
  unfold Posterior.average signal
  simp only [Equiv.coe_addRight]
  rw [sum_coe_sort B (fun x => marked H (d+i+x))]
  congr 1
  apply sum_congr rfl
  intro x _
  congr 1
  abel

/-- A usable upper bound on marked probability times relative dimension for
the half-spectrum. The reference Riesz-product expectation is at most two. -/
noncomputable def spectrumFee (S B M : Finset G) (k : ℕ) : ℝ :=
  16*((16*walkPrice S M k + 1) * max 0 (Real.log (((B-S).card:ℝ)/B.card)) + Real.log 2)

theorem dimension_fee {Γ : Type*} [Fintype Γ] (S B M : Finset G)
    (hS : S.Nonempty) (hB : B.Nonempty) (m k : ℕ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (budget : (m:ℝ)*κ ≤ 16*walkPrice S M k + κ)
    (χ : Γ → AddChar G Circle)
    (hrel : ∀ c : Γ → ℂ, (∀ j, ‖c j‖ ≤ 1) →
      (∑ x : ↥S, (S.card:ℝ)⁻¹ * ∏ j, (1+(c j*(χ j (x:G):ℂ)).re)) ≤ 2)
    (hspec : ∀ j, 1/2 ≤ (FourierKernel.symbol S B m (χ j)).re) :
    (Fintype.card Γ:ℝ) * κ ≤ spectrumFee S B M k := by
  have dim := Posterior.spectral_dimension S B m hS hB χ (by norm_num : (0:ℝ)<2) hrel hspec
  let A : ℝ := Real.log (((B-S).card:ℝ)/B.card)
  change (Fintype.card Γ:ℝ) * (1/2) ≤ 8 * ((m:ℝ)*A + Real.log 2) at dim
  have ha : A ≤ max 0 A := le_max_right _ _
  have hz : 0 ≤ max 0 A := le_max_left _ _
  have r2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have dm := mul_le_mul_of_nonneg_right dim hκ
  have aa := mul_le_mul_of_nonneg_left ha (mul_nonneg (Nat.cast_nonneg m) hκ)
  have bb := mul_le_mul_of_nonneg_right (budget.trans (add_le_add_right hκ1 _)) hz
  have cc := mul_le_mul_of_nonneg_right hκ1 r2
  change _ ≤ 16*((16*walkPrice S M k + 1)*max 0 A + Real.log 2)
  nlinarith only [dm,aa,bb,cc]


/-- An actual unweighted posterior at a literal entropy-selected mark. Given
only S,B,M and log-density information about their input sum B+M, it
constructs the mark, batch and source peak. Any relatively dissociated
half-spectrum family of that chosen posterior has the stated price per log
gain. The spectral conclusion is for the very same peak returned above. -/
theorem realized_entropy_sampler (S B M : Finset G) (hS : S.Nonempty)
    (hB : B.Nonempty) (hM : M.Nonempty) (k : ℕ) (hk : 0 < k) {W D K : ℝ}
    (hW : 0 < W) (hD : 4 * Real.log 2 ≤ D)
    (hmean : D ≤ shannonDeficit W (convMass (Bohr.uniform B) (Bohr.uniform M)))
    (hcap : ∀ z, Real.log (W * convMass (Bohr.uniform B) (Bohr.uniform M) z) ≤ K) :
    ∃ (t : ℝ) (H : Finset G) (m : ℕ) (z : G),
      D/2 ≤ t ∧ H.Nonempty ∧
      H = level (fun x => Real.log (W * convMass (Bohr.uniform B) (Bohr.uniform M) x)) t ∧
      0 < m ∧
      (m:ℝ)*(∑ x ∈ H, convMass (Bohr.uniform B) (Bohr.uniform M) x) ≤
        16*walkPrice S M k + 1 ∧
      (∑ x ∈ H, convMass (Bohr.uniform B) (Bohr.uniform M) x)/2 ≤
        ∑ x ∈ H, convMass (walkSource S B m k) (Bohr.uniform M) x ∧
      0 < W * walkSource S B m k z ∧ t/2 ≤ Real.log (W * walkSource S B m k z) ∧
      ∀ {Γ : Type*} [Fintype Γ] (χ : Γ → AddChar G Circle),
        (∀ c : Γ → ℂ, (∀ j, ‖c j‖ ≤ 1) →
          (∑ x : ↥S, (S.card:ℝ)⁻¹ * ∏ j, (1+(c j*(χ j (x:G):ℂ)).re)) ≤ 2) →
        (∀ j, 1/2 ≤ (FourierKernel.symbol S B m (χ j)).re) →
        (Fintype.card Γ:ℝ) ≤
          (4*(1+Real.log (2*K/D)/Real.log 2)*spectrumFee S B M k/D) *
            Real.log (W * walkSource S B m k z) := by
  classical
  let p := convMass (Bohr.uniform B) (Bohr.uniform M)
  have pn : ∑ z, p z = 1 := conv_normalized _ _ (Bohr.uniform_mass B hB) (Bohr.uniform_mass M hM)
  have pp z : 0 ≤ p z := conv_nonneg _ _ (uniform_nonneg B) (uniform_nonneg M) z
  have mean : D ≤ ∑ z, p z * Real.log (W * p z) := by rw [score_mean _ hW pn]; exact hmean
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have dpos : 0 < D := by linarith
  obtain ⟨t,H,ht,hH,heq,hchosen,hcontrast⟩ := from_cap p hW pp pn dpos mean hcap
  let κ := ∑ x ∈ H, p x
  have nn : 0 ≤ κ := sum_nonneg (fun x _ => pp x)
  have hκ1 : κ ≤ 1 := by
    apply le_trans _ pn.le
    exact sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun x _ _ => pp x)
  have cp := sum_le_sum (fun x (_ : x ∈ (univ : Finset G)) =>
    mul_le_mul_of_nonneg_left (hcap x) (pp x))
  change (∑ x, p x * Real.log (W * p x)) ≤ ∑ x, p x * K at cp
  rw [←sum_mul,pn,one_mul] at cp
  have dK := mean.trans cp
  have lratio : 0 < Real.log (2*K/D) := Real.log_pos ((lt_div_iff₀ dpos).2 (by linarith))
  have jp : 0 < 1 + Real.log (2*K/D)/Real.log 2 := by positivity
  have lpos : 0 < D/(2*(1+Real.log (2*K/D)/Real.log 2)) := div_pos dpos (mul_pos (by norm_num) jp)
  have hκ : 0 < κ := by
    change D/(2*(1+Real.log (2*K/D)/Real.log 2)) ≤ t*κ at hchosen
    exact (mul_pos_iff_of_pos_left (by linarith : 0 < t)).1 (lpos.trans_le hchosen)
  obtain ⟨m,hm,hbudget,hret⟩ := actual_half_hit S B M H hS hB hM k hk (κ := κ) rfl hκ
  rw [← post_mark] at hret
  obtain ⟨z,hz,hg⟩ := gain_of_retained (walkSource S B m k) (Bohr.uniform M)
    H hH hW (uniform_nonneg M) (Bohr.uniform_mass M hM) hcontrast hret
  have hg' : t/2 ≤ Real.log (W * walkSource S B m k z) := by linarith
  refine ⟨t,H,m,z,ht,hH,heq,hm,hbudget.trans (add_le_add_right hκ1 _),hret,hz,hg',?_⟩
  intro Γ _ χ rel spec
  have fee := dimension_fee S B M hS hB m k hκ.le hκ1 hbudget χ rel spec
  exact rank_of_hit dpos jp hκ.le (by linarith) hg' hchosen (Nat.cast_nonneg _) fee

end R3.EntropyLevel
