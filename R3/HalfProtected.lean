import R3.ProtectedFrames

/-! A protected Bohr refinement with a constant radius loss. Start the
integer-width pencil at floor(R/2), then increase each width by a common
number of small, coordinate-dependent steps. This preserves small widths
even when the rank exceeds an individual coordinate width. -/

open Finset
namespace R3.DensePhysical
open PhysicalChart (Frame)

private theorem slow_pair (v : ℕ → ℕ) (k : ℕ) (h : v k < 2^k*v 0) :
    ∃ j < k, v (j+1) ≤ 2*v j := by
  by_contra! bad
  have grow (j : ℕ) (hj : j ≤ k) : 2^j*v 0 ≤ v j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have a := Nat.mul_le_mul_left 2 (ih (by omega))
      have b := bad j (by omega)
      nlinarith only [a, b]
  exact (not_lt_of_ge (grow k le_rfl)) h

theorem exists_half_radius_protected {n : ℕ} [NeZero n] (B : Frame n) :
    ∃ B' : Frame n, B'.rank = B.rank ∧ B'.window ⊆ B.window ∧
      B'.radius = B.radius / 2 ∧ Protected B' := by
  let k := 4*(B.rank+2)
  let u (i : Fin B.rank) := B.width i / (4*k)
  let w (j : ℕ) (i : Fin B.rank) := B.width i / 2 + j*u i
  let v (j : ℕ) := (Bohr.window B.freq (w j)).card
  have wle {j : ℕ} (hj : j ≤ k) (i : Fin B.rank) : w j i ≤ B.width i := by
    have quarter : 4*(k*u i) ≤ B.width i := by
      simpa [u, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.div_mul_le_self (B.width i) (4*k)
    have m := Nat.mul_le_mul_right (u i) hj
    have half := Nat.div_mul_le_self (B.width i) 2
    dsimp [w]
    omega
  have pack : v k ≤ 5^B.rank*v 0 := by
    have h := Bohr.local_packing B.freq (w k) (w 0)
    apply h.trans
    apply Nat.mul_le_mul_right
    calc
      _ ≤ ∏ _i : Fin B.rank, (5 : ℕ) := by
        apply Finset.prod_le_prod
        intro i _
        have hwidth := wle (j := k) le_rfl i
        have den : w 0 i = B.width i / 2 := by simp [w]
        rw [den]
        have dd : 2*(w k i) / (B.width i/2+1) ≤ 4 :=
          Nat.div_le_of_le_mul (by omega)
        omega
      _ = _ := by simp
  have gap : 5^B.rank < 2^k := by
    have base : (5:ℕ) ≤ 2^4 := by decide
    calc
      _ ≤ ((2:ℕ)^4)^B.rank := Nat.pow_le_pow_left base _
      _ = 2^(4*B.rank) := (pow_mul _ _ _).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [k]; omega)
  have growth : v k < 2^k*v 0 := pack.trans_lt (Nat.mul_lt_mul_of_pos_right gap
    (Finset.card_pos.mpr ⟨0, Bohr.zero_mem B.freq _⟩))
  obtain ⟨j, hj, good⟩ := slow_pair v k growth
  let B' : Frame n := {
    rank := B.rank
    freq := B.freq
    width := w j
    radius := B.radius/2
    radius_pos := div_pos B.radius_pos (by norm_num)
    radius_le := by linarith [B.radius_le]
    fits := by
      intro i
      have hw : B.width i+1 ≤ 2*(w j i+1) := by dsimp [w]; omega
      have hw' : (B.width i:ℝ)+1 ≤ 2*((w j i:ℝ)+1) := by exact_mod_cast hw
      linarith [B.fits i] }
  refine ⟨B', rfl, Bohr.mono B.freq (wle hj.le), rfl, ?_⟩
  apply le_trans _ good
  apply Finset.card_le_card
  apply Bohr.mono
  intro i
  change w j i + w j i / (1024 * (B.rank+2)) ≤ w (j+1) i
  have hd : 4*k ≤ 1024*(B.rank+2) := by dsimp [k]; omega
  have hk : 0 < 4*k := by dsimp [k]; omega
  have small : w j i / (1024*(B.rank+2)) ≤ u i :=
    (Nat.div_le_div_left hd hk).trans (Nat.div_le_div_right (wle hj.le i))
  dsimp [w] at small ⊢
  rw [Nat.add_mul, Nat.one_mul]
  omega

end R3.DensePhysical
