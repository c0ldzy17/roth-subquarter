import R3.EntropyPosterior
import R3.CyclicCutoff

/-! # Fourier truncation of the actual cyclic posterior

The sampled kernel, its half-spectrum and its k-step smoothing share the
same sample count. A shift controlling that half-spectrum changes a bounded
smoothed test by a Bernstein term and two explicitly bounded tails.
-/
open Finset Matrix Complex
namespace R3.EntropyLevel
open R3.Bernstein R3.AdditivePath
variable {n : ℕ} [NeZero n]

noncomputable def frequency (r : ZMod n) : AddChar (ZMod n) Circle := ZMod.toCircle.mulShift r

noncomputable def walkC (S B : Finset (ZMod n)) (m k : ℕ) (f : ZMod n → ℂ) (i : ZMod n) : ℂ :=
  ∑ j, (((kernel S B m)^k) i j : ℝ) * f j

private theorem one_phase (S B : Finset (ZMod n)) (m : ℕ) (r i : ZMod n) :
    (∑ j, (kernel S B m i j : ℂ) * phase r j) =
      FourierKernel.symbol S B m (frequency r) * phase r i := by
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => (kernel S B m i j : ℂ) * phase r j)]
  unfold FourierKernel.symbol
  rw [sum_mul]
  apply sum_congr rfl
  intro d _
  simp only [Equiv.coe_addRight, ShiftLaw.kernel_is_shift, add_sub_cancel_right, phase_arg_add]
  change _ = ((_ : ℂ) * phase r d) * phase r i
  ring

theorem walk_phase (S B : Finset (ZMod n)) (m k : ℕ) (r i : ZMod n) :
    walkC S B m k (phase r) i = FourierKernel.symbol S B m (frequency r)^k * phase r i := by
  induction k generalizing i with
  | zero => simp [walkC, Matrix.one_apply, apply_ite, ite_mul]
  | succ k ih =>
    unfold walkC
    rw [pow_succ']
    simp only [Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
    rw [sum_comm]
    have row j : (∑ x, ((kernel S B m i j : ℝ):ℂ) * ((((kernel S B m)^k) j x : ℝ):ℂ) *
      phase r x) = (kernel S B m i j : ℂ) * (FourierKernel.symbol S B m (frequency r)^k * phase r j) := by
      rw [← ih]
      unfold walkC
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    simp_rw [row, mul_left_comm (kernel S B m i _ : ℂ) (FourierKernel.symbol S B m _ ^ k)]
    rw [←mul_sum, one_phase, pow_succ]
    ring

theorem walk_synth (S B : Finset (ZMod n)) (m k : ℕ) (a : ZMod n → ℂ) (x : ZMod n) :
    walkC S B m k (synth univ a) x =
      synth univ (fun r => a r * FourierKernel.symbol S B m (frequency r)^k) x := by
  unfold walkC synth
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp_rw [mul_left_comm (_ : ℂ) (a r) (phase r _)]
  rw [←mul_sum]
  have h := walk_phase S B m k r x
  unfold walkC at h
  rw [h]
  ring

noncomputable def coefficients (f : ZMod n → ℂ) (r : ZMod n) : ℂ :=
  (n:ℂ)⁻¹ * (ZMod.dft f r)

theorem reconstruct (f : ZMod n → ℂ) : synth univ (coefficients f) = f := by
  funext x
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at h
  simp only [smul_eq_mul, mul_sum] at h
  unfold synth coefficients
  convert h using 1
  apply sum_congr rfl
  intro j _
  unfold phase
  ring

noncomputable def detected (S B : Finset (ZMod n)) (m : ℕ) : Finset (ZMod n) :=
  univ.filter fun r => 1/2 ≤ ‖FourierKernel.symbol S B m (frequency r)‖

/-- The retained half-spectrum approximates the actual k-step walk
uniformly with its initial coefficient norm, discounted by 2 to the k. -/
theorem actual_tail (S B : Finset (ZMod n)) (m k : ℕ) (f : ZMod n → ℂ) (x : ZMod n) :
    ‖walkC S B m k f x - synth (detected S B m)
      (fun r => coefficients f r * FourierKernel.symbol S B m (frequency r)^k) x‖ ≤
      (1/2:ℝ)^k * ∑ r, ‖coefficients f r‖ := by
  classical
  let L := detected S B m
  let F := fun r => coefficients f r * FourierKernel.symbol S B m (frequency r)^k * phase r x
  have repr : walkC S B m k f x = ∑ r, F r := by
    rw [←reconstruct f,walk_synth]
    rfl
  rw [repr]
  change ‖(∑ r,F r) - ∑ r ∈ L,F r‖ ≤ _
  have remove := sum_sdiff (subset_univ L) (f := F)
  rw [←remove, add_sub_cancel_right]
  calc
    _ ≤ ∑ r ∈ univ \ L, ‖F r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ univ \ L, (1/2:ℝ)^k * ‖coefficients f r‖ := by
      apply sum_le_sum
      intro r hr
      have hlow : ‖FourierKernel.symbol S B m (frequency r)‖ ≤ 1/2 := by
        have notmem := (mem_sdiff.mp hr).2
        simp [L,detected] at notmem
        simpa only [one_div] using notmem.le
      dsimp [F]
      rw [norm_mul,norm_mul,norm_pow,phase_norm,mul_one,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlow _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => by positivity)


private theorem walk_norm (S B : Finset (ZMod n)) (hS : S.Nonempty) (hB : B.Nonempty)
    (m k : ℕ) (f : ZMod n → ℂ) {H : ℝ} (cap : ∀ x, ‖f x‖ ≤ H) (x : ZMod n) :
    ‖walkC S B m k f x‖ ≤ H := by
  unfold walkC
  calc
    _ ≤ ∑ j, ‖(((kernel S B m)^k) x j : ℂ)*f j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ((kernel S B m)^k) x j * H := by
      apply sum_le_sum
      intro j _
      have nn := Reversible.pow_nonnegative _ (kernel_nonnegative S B m) k x j
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (cap j) nn
    _ = H := by rw [← sum_mul,kernel_power_rows S B hS hB,one_mul]

/-- Every shift in the near-annihilator of the actual detected spectrum
preserves the true smoothed signal. The coefficient norm enters only in the
decaying error. -/
theorem actual_bohr_drift (S B : Finset (ZMod n)) (hS : S.Nonempty) (hB : B.Nonempty)
    (m k : ℕ) (f : ZMod n → ℂ) (x b : ZMod n) {ν H : ℝ}
    (hn : 0 ≤ ν) (hn1 : ν ≤ 1) (hH : 0 ≤ H) (cap : ∀ z, ‖f z‖ ≤ H)
    (hb : ∀ r ∈ detected S B m, ‖phase r b - 1‖ ≤ ν) :
    let E := (1/2:ℝ)^k * ∑ r, ‖coefficients f r‖
    ‖walkC S B m k f (x+b) - walkC S B m k f x‖ ≤ 2*E + 4*Real.pi*ν*(H+E) := by
  let L := detected S B m
  let a := fun r => coefficients f r * FourierKernel.symbol S B m (frequency r)^k
  let P := synth L a
  let F := walkC S B m k f
  let E := (1/2:ℝ)^k * ∑ r, ‖coefficients f r‖
  have non : 0 ≤ E := by dsimp [E]; positivity
  have tail (z) : ‖F z-P z‖ ≤ E := actual_tail S B m k f z
  have rev (z) : ‖P z-F z‖ ≤ E := by rw [norm_sub_rev]; exact tail z
  have pc (z) : ‖P z‖ ≤ H+E := calc
    _ = ‖F z + (P z-F z)‖ := by congr 1; abel
    _ ≤ ‖F z‖ + ‖P z-F z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (walk_norm S B hS hB m k f cap z) (rev z)
  have cb := CyclicCutoff.cyclic_bernstein L a x b hn hn1 (add_nonneg hH non) hb pc
  change ‖P (x+b)-P x‖ ≤ _ at cb
  change ‖F (x+b)-F x‖ ≤ _
  calc
    _ = ‖(F (x+b)-P (x+b))+(P (x+b)-P x)+(P x-F x)‖ := by congr 1; abel
    _ ≤ ‖F (x+b)-P (x+b)‖+‖P (x+b)-P x‖+‖P x-F x‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by change _ ≤ 2*E + 4*Real.pi*ν*(H+E); linarith [tail (x+b),rev x]


/-- The concrete cyclic Bohr set cut out by all detected frequencies. -/
noncomputable def markWindow (S B : Finset (ZMod n)) (m : ℕ) (ν : ℝ) : Finset (ZMod n) :=
  univ.filter fun b => ∀ r ∈ detected S B m, ‖phase r b-1‖ ≤ ν

theorem zero_mem_markWindow (S B : Finset (ZMod n)) (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    0 ∈ markWindow S B m ν := by
  refine mem_filter.mpr ⟨mem_univ _,fun r _ => ?_⟩
  simpa [phase, AddChar.map_zero_eq_one] using hν

private theorem cast_walk (S B : Finset (ZMod n)) (m k : ℕ) (f : ZMod n → ℝ) (x : ZMod n) :
    walkC S B m k (fun y => (f y:ℂ)) x = (R3.Posterior.smooth S B m k f x : ℂ) := by
  simp [walkC,Posterior.smooth,Complex.ofReal_sum]

/-- A physically generated Bohr set preserves the chosen hit simultaneously
at every shift. The only analytic size input here is the explicitly stated
tail cutoff, which uses the Fourier norm of the original observable and is
independent of the newly selected batch. -/
theorem actual_mark_window (S B M H : Finset (ZMod n))
    (hS : S.Nonempty) (hB : B.Nonempty) (hM : M.Nonempty) (k : ℕ) (hk : 0 < k)
    {κ ν : ℝ} (hκ : κ = ∑ x ∈ H, AdaptiveEntropy.convMass (Bohr.uniform B) (Bohr.uniform M) x)
    (hp : 0 < κ) (hn : 0 ≤ ν) (hn1 : ν ≤ 1)
    (cutoff : let E := (1/2:ℝ)^k * ∑ r, ‖coefficients (fun x => (signal B (marked H) x:ℂ)) r‖
      2*E + 4*Real.pi*ν*(1+E) ≤ κ/4) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ)*κ ≤ 16*walkPrice S M k + κ ∧
      0 ∈ markWindow S B m ν ∧ ∀ b ∈ markWindow S B m ν,
        κ/4 ≤ Posterior.average M (fun i => Posterior.smooth S B m k (signal B (marked H)) (i+b)) := by
  classical
  obtain ⟨m,hm,fee,ret⟩ := actual_half_hit S B M H hS hB hM k hk hκ hp
  refine ⟨m,hm,fee,zero_mem_markWindow S B m hn,?_⟩
  intro b hb
  let f := signal B (marked H)
  have one (x : ZMod n) : f x ≤ 1 := by
    have v (b : ↥B) : marked H (x+b) ≤ 1 := by by_cases h : x+b ∈ H <;> simp [marked,h]
    have hsum := sum_le_sum (s := (univ : Finset ↥B)) (fun b _ => v b)
    change (∑ b : ↥B, marked H (x+b)) / B.card ≤ 1
    rw [div_le_one (by exact_mod_cast hB.card_pos)]
    simpa using hsum
  have nn (x : ZMod n) : 0 ≤ f x := by
    unfold f signal
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro b _
    by_cases h : x+b ∈ H <;> simp [marked,h]
  have obs (x : ZMod n) : ‖(f x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn x)]
    exact one x
  have cap (i : ZMod n) : Posterior.smooth S B m k f i - κ/4 ≤ Posterior.smooth S B m k f (i+b) := by
    have drift := actual_bohr_drift S B hS hB m k (fun x => (f x:ℂ)) i b
      hn hn1 zero_le_one obs (mem_filter.mp hb).2
    have lim := drift.trans cutoff
    simp only [cast_walk,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at lim
    linarith [(abs_le.mp lim).1]
  have avg := sum_le_sum (s := M) (fun i _ => cap i)
  have hcnt : 0 < (M.card : ℝ) := by exact_mod_cast hM.card_pos
  unfold Posterior.average at ret ⊢
  have initial := (le_div_iff₀ hcnt).1 ret
  rw [le_div_iff₀ hcnt]
  simp only [sum_sub_distrib, sum_const,nsmul_eq_mul] at avg
  change κ/2 * M.card ≤ ∑ i ∈ M, Posterior.smooth S B m k f i at initial
  change κ/4 * M.card ≤ ∑ i ∈ M, Posterior.smooth S B m k f (i+b)
  nlinarith


/-- For a positive hit, both the number of shifts and the Bohr tolerance
are computed from the actual hit and the algebra norm of the observable.
In particular no Fourier-tail or annihilator assumption is needed. -/
theorem explicit_mark_window (S B M H : Finset (ZMod n))
    (hS : S.Nonempty) (hB : B.Nonempty) (hM : M.Nonempty) {κ : ℝ}
    (hκ : κ = ∑ x ∈ H, AdaptiveEntropy.convMass (Bohr.uniform B) (Bohr.uniform M) x)
    (hp : 0 < κ) :
    let A := ∑ r, ‖coefficients (fun x => (signal B (marked H) x:ℂ)) r‖
    let ν := κ / (64*(1+Real.pi))
    ∃ (k m : ℕ), 0 < k ∧ (k:ℝ) < 1 + Real.log (64*max 1 A/κ)/Real.log 2 ∧
      0 < m ∧ (m:ℝ)*κ ≤ 16*walkPrice S M k + κ ∧
      0 ∈ markWindow S B m ν ∧ ∀ b ∈ markWindow S B m ν,
        κ/4 ≤ Posterior.average M (fun i => Posterior.smooth S B m k (signal B (marked H)) (i+b)) := by
  classical
  let A := ∑ r, ‖coefficients (fun x => (signal B (marked H) x:ℂ)) r‖
  let ν := κ / (64*(1+Real.pi))
  have hκ1 : κ ≤ 1 := by
    rw [hκ]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun x _ _ =>
      AdaptiveEntropy.conv_nonneg _ _ (uniform_nonneg B) (uniform_nonneg M) x))
    exact (AdaptiveEntropy.conv_normalized _ _ (Bohr.uniform_mass B hB) (Bohr.uniform_mass M hM)).le
  have two : κ ≤ 32*max 1 A := by linarith [le_max_left (1:ℝ) A]
  obtain ⟨hk,hA,hsize⟩ := horizon_spec hp two
  let k := horizon κ (32*max 1 A)
  have nt : 0 ≤ ν := by dsimp [ν]; positivity
  have den : 0 < 64*(1+Real.pi) := by positivity
  have n1 : ν ≤ 1 := (div_le_iff₀ den).2 (by linarith [Real.pi_pos])
  have p2 : 0 < (2:ℝ)^k := by positivity
  have E : (1/2:ℝ)^k * A ≤ κ/64 := by
    rw [one_div,inv_pow,←div_eq_inv_mul,div_le_iff₀ p2]
    change 32*max 1 A ≤ κ/2 * 2^k at hA
    nlinarith [le_max_right (1:ℝ) A]
  have small : 4*Real.pi*ν ≤ κ/16 := by
    dsimp [ν]
    rw [←mul_div_assoc,div_le_iff₀ den]
    nlinarith
  have tol : 2*((1/2:ℝ)^k*A) + 4*Real.pi*ν*(1+(1/2:ℝ)^k*A) ≤ κ/4 := by
    have bnd : 1+(1/2:ℝ)^k*A ≤ 2 := by linarith
    have mult := mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ 4*Real.pi*ν)
    linarith
  obtain ⟨m,hm,budget,zero,ret⟩ := actual_mark_window S B M H hS hB hM k hk hκ hp nt n1 tol
  refine ⟨k,m,hk,?_,hm,budget,zero,ret⟩
  change (k:ℝ) < 1+Real.log (64*max 1 A/κ)/Real.log 2
  change (k:ℝ) < 1 + Real.log (2 * (32 * max 1 A) / κ) / Real.log 2 at hsize
  simpa only [←mul_assoc,show (2:ℝ)*32=64 from by norm_num] using hsize

end R3.EntropyLevel
