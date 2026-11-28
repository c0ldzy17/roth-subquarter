import R3.EntropyLevel

/-! Select a single affordable window from the moderate trials. The fee of
trial i is limited by its preceding source cap. Its own measured peak controls
the next cap. Repeated failures would halve that cap below its final floor. -/

namespace R3.ModerateTrialSelection

/-- J trials suffice if the initial cap is strictly below 2^J and the final
cap is at least one. No monotonicity of the cap on successful trials is needed. -/
theorem select_trial {J : ℕ} {fee gain cap : ℕ → ℝ} {D K : ℝ}
    (hD : 0 ≤ D) (start : cap 0 < (2 : ℝ)^J) (last : 1 ≤ cap J)
    (cost : ∀ i < J, fee i ≤ D * cap i)
    (nextCap : ∀ i < J, cap (i+1) ≤ K * gain i) :
    ∃ i < J, fee i ≤ (2*K*D)*gain i := by
  by_contra! expensive
  have halve (i : ℕ) (hi : i < J) : 2 * cap (i+1) < cap i := by
    have a := mul_le_mul_of_nonneg_left (nextCap i hi) (show 0 ≤ 2*D by positivity)
    have b := expensive i hi
    have c := cost i hi
    have d : 0 < D := lt_of_le_of_ne hD (by
      rintro rfl
      simp at b c
      linarith)
    apply (mul_lt_mul_iff_right₀ d).mp
    nlinarith only [a,b,c]
  have telescopes (k : ℕ) (hk : k ≤ J) : (2:ℝ)^k * cap k ≤ cap 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have chain := mul_le_mul_of_nonneg_left (halve k (by omega)).le
        (show 0 ≤ (2:ℝ)^k by positivity)
      calc
        (2:ℝ)^(k+1) * cap (k+1) = 2^k*(2*cap (k+1)) := by rw [pow_succ]; ring
        _ ≤ 2^k*cap k := chain
        _ ≤ cap 0 := ih (by omega)
  have lower := mul_le_mul_of_nonneg_left last (show 0 ≤ (2:ℝ)^J by positivity)
  linarith [telescopes J le_rfl]

/-- At trial zero the density bound supplies the cap. All later caps use
the measured original-source peak, including the factor 2 in the envelope. -/
noncomputable def sourceCap (initial : ℝ) (peak : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | i+1 => 1 + Real.log (2*peak i)

noncomputable def length (L : ℝ) : ℕ := EntropyLevel.horizon 1 (2+L)

theorem length_spec {L : ℝ} (hL : 0 ≤ L) :
    0 < length L ∧ 2+L < (2:ℝ)^length L ∧
    (length L : ℝ) < 1 + Real.log (2*(2+L))/Real.log 2 := by
  obtain ⟨pos,big,small⟩ := EntropyLevel.horizon_spec (D:=1) (K:=2+L)
    (by norm_num) (by linarith)
  refine ⟨pos,?_,?_⟩
  · change 2+L < (2:ℝ)^(EntropyLevel.horizon 1 (2+L))
    linarith
  · simpa [length] using small

/-- A logarithmically long sequence produces a trial whose actual fee is
linear in its corrected log gain. D may be the common factor consisting of
the companion price, inverse squared accuracy and one logarithmic cutoff. -/
theorem select_peak {L γ η D : ℝ} {peak fee : ℕ → ℝ}
    (hL : 0 ≤ L) (hγ : 0 < γ) (hη : 0 < η) (hη1 : η ≤ 1) (hD : 0 ≤ D)
    (pos : ∀ i < length L, 0 < peak i)
    (floor : ∀ i < length L, γ ≤ Real.log (η*peak i))
    (cost : ∀ i < length L, fee i ≤ D * sourceCap (2+L) peak i) :
    ∃ i < length L, fee i ≤ (2*(1+(1+Real.log (2/η))/γ)*D)*Real.log (η*peak i) := by
  obtain ⟨jpos,initial,_⟩ := length_spec hL
  have x : 0 ≤ Real.log (2/η) := Real.log_nonneg ((le_div_iff₀ hη).2 (by linarith))
  have split (i : ℕ) (h : i < length L) :
      Real.log (2*peak i) = Real.log (2/η) + Real.log (η*peak i) := by
    rw [← Real.log_mul (div_pos (by norm_num) hη).ne' (mul_pos hη (pos i h)).ne']
    congr 1
    field_simp
  have last : 1 ≤ sourceCap (2+L) peak (length L) := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero jpos.ne'
    have h : i < length L := by omega
    rw [hi,sourceCap,split i h]
    linarith [floor i h]
  apply select_trial hD (cap := sourceCap (2+L) peak) (gain := fun i => Real.log (η*peak i))
    (by simpa [sourceCap] using initial) last cost
  intro i hi
  rw [sourceCap,split i hi]
  have z : 0 ≤ (1 + Real.log (2/η))/γ := by positivity
  have cmp := mul_le_mul_of_nonneg_left (floor i hi) z
  have cancel : ((1 + Real.log (2/η))/γ)*γ = 1 + Real.log (2/η) :=
    div_mul_cancel₀ _ hγ.ne'
  rw [cancel] at cmp
  linarith

end R3.ModerateTrialSelection
