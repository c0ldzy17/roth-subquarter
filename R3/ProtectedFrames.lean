import R3.DensePhysical

/-! Choosing a dense-terminal-protected ordinary Bohr subwindow preserves
the full frequency list and costs a factor 16(d+2) in certified radius. -/

namespace R3.DensePhysical

open PhysicalChart (Frame State)

variable {n : ℕ} [NeZero n]

theorem full_protected : Protected (PhysicalChart.fullFrame n) := by
  unfold Protected
  rw [PhysicalChart.full_window]
  have h := Finset.card_le_univ (Bohr.window (PhysicalChart.fullFrame n).freq
    (fun i => (PhysicalChart.fullFrame n).width i+
      (PhysicalChart.fullFrame n).width i/(1024*((PhysicalChart.fullFrame n).rank+2))))
  simp only [Finset.card_univ]
  omega

/-- This regularization is for a window on which each individual displacement
satisfies the required approximation. It therefore remains valid after
restriction to the selected subwindow. -/
theorem exists_protected_refinement (B : Frame n) :
    ∃ B' : Frame n, B'.rank = B.rank ∧ B'.window ⊆ B.window ∧
      B'.radius = B.radius / (16*((B.rank:ℝ)+2)) ∧ Protected B' := by
  let k := 4*(B.rank+2)
  let u (i : Fin B.rank) := B.width i / (4*k)
  have hk : 0<k := by dsimp [k]; omega
  have power : (5:ℝ)^B.rank ≤ 2^k := by
    have base : (5:ℝ) ≤ 2^4 := by norm_num
    calc
      _ ≤ (2^4:ℝ)^B.rank := pow_le_pow_left₀ (by norm_num) base _
      _ = (2:ℝ)^(4*B.rank) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega)
  obtain ⟨j, hj, grow⟩ := Bohr.exists_regular_step B.freq u hk
    (e := 1) (by norm_num) (by norm_num only [one_add_one_eq_two, Fintype.card_fin]; exact power)
  let w (i : Fin B.rank) := (2*k+2*j)*u i
  have lower (i : Fin B.rank) : B.width i + 1 ≤ (4*k) * (w i + 1) := by
    have hmod := Nat.mod_lt (B.width i) (by omega : 0 < 4*k)
    have hdiv := Nat.mod_add_div (B.width i) (4*k)
    have small : u i ≤ w i := by
      dsimp [w]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have rounding : B.width i+1 ≤ (4*k)*(u i+1) := by
      dsimp [u]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact rounding.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right small 1))
  let B' : Frame n := {
    rank := B.rank
    freq := B.freq
    width := w
    radius := B.radius/(4*k:ℕ)
    radius_pos := div_pos B.radius_pos (by exact_mod_cast (by omega : 0<4*k))
    radius_le := by
      apply (div_le_one (by exact_mod_cast (by omega : 0<4*k) : (0:ℝ)<(4*k:ℕ))).2
      exact B.radius_le.trans (by exact_mod_cast (by omega : 1≤4*k))
    fits := by
      intro i
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by exact_mod_cast (by omega : 0<4*k) : (0:ℝ)<(4*k:ℕ))).2
      have hlow : (B.width i:ℝ)+1 ≤ (4*k:ℕ) * ((w i:ℝ)+1) := by exact_mod_cast lower i
      simpa only [mul_comm ((4*k:ℕ):ℝ)] using (B.fits i).trans hlow }
  refine ⟨B', rfl, ?_, ?_, ?_⟩
  · apply Bohr.mono
    intro i
    exact (Nat.mul_le_mul_right (u i) (by omega : 2*k+2*j ≤ 4*k)).trans
      (by simpa [u, Nat.mul_comm] using Nat.div_mul_le_self (B.width i) (4*k))
  · change B.radius / ((4*k:ℕ):ℝ) = _
    dsimp [k]
    push_cast
    ring
  · have growNat : (Bohr.window B.freq (fun i => (2*k+2*j+2)*u i)).card ≤
        2*(Bohr.window B.freq w).card := by
      norm_num only [one_add_one_eq_two] at grow
      exact_mod_cast grow
    apply le_trans _ growNat
    apply Finset.card_le_card
    apply Bohr.mono
    intro i
    change w i + w i/(1024*(B.rank+2)) ≤ (2*k+2*j+2)*u i
    have factor : 2*k+2*j ≤ 1024*(B.rank+2) := by dsimp [k] at *; omega
    have divBound : w i/(1024*(B.rank+2)) ≤ u i := by
      apply Nat.div_le_of_le_mul
      simpa [w, Nat.mul_comm] using Nat.mul_le_mul_right (u i) factor
    rw [Nat.add_mul (2*k+2*j) 2 (u i)]
    exact Nat.add_le_add_left (divBound.trans (by omega : u i ≤ 2 * u i)) (w i)

end R3.DensePhysical
