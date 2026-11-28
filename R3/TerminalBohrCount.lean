import R3.CyclicExtremizer
import R3.Bohr

/-! Turning an arithmetic lower bound on the number of ordered progressions
in an actual progression-free set into a logarithmic upper bound on the
ambient group order. The widths may differ coordinate by coordinate. -/

open Finset
open scoped BigOperators
namespace R3.TerminalBohrCount

theorem packing_coordinate {n r : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hwidth : ρ * n ≤ (r : ℝ)+1) :
    (((2*(n-1))/(r+1)+1 : ℕ) : ℝ) ≤ 1+2/ρ := by
  have hdiv : ((2*(n-1)/(r+1) : ℕ) : ℝ) ≤ ((2*(n-1) : ℕ) : ℝ)/(r+1 : ℕ) :=
    Nat.cast_div_le
  have hr : 0 < (r : ℝ)+1 := by positivity
  have nn : (((n-1 : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hnum : (((2*(n-1) : ℕ) : ℝ))*ρ ≤ 2*((r : ℝ)+1) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right nn hρ.le, hwidth]
  have hd : (((2*(n-1) : ℕ) : ℝ))/((r : ℝ)+1) ≤ 2/ρ :=
    (div_le_div_iff₀ hr hρ).mpr hnum
  push_cast at hd hdiv ⊢
  linarith

/-- A rank-and-radius lower bound for the size of the actual cyclic Bohr
window, including the case of a width smaller than one residue step. -/
theorem ambient_le_window {G Γ : Type*} [AddCommGroup G] [Fintype G] [Fintype Γ]
    {n : ℕ} [NeZero n] (χ : Γ → G →+ ZMod n) (r : Γ → ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hwidth : ∀ i, ρ*n ≤ (r i : ℝ)+1) :
    (Fintype.card G : ℝ) ≤ (1+2/ρ)^(Fintype.card Γ) * (R3.Bohr.window χ r).card := by
  classical
  have h := R3.Bohr.global_packing χ r
  have h' : (Fintype.card G : ℝ) ≤
      (∏ i, (((2*(n-1))/(r i+1)+1 : ℕ) : ℝ)) * (R3.Bohr.window χ r).card := by
    exact_mod_cast h
  apply h'.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using (prod_le_prod₀ (s := (univ : Finset Γ))
    (f := fun i => (((2*(n-1))/(r i+1)+1 : ℕ) : ℝ)) (g := fun _ => 1+2/ρ)
    (fun _ _ => by positivity) (fun i _ => packing_coordinate hρ (hwidth i)))

private theorem log_card_bound {m α U V P Q : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hU : 0 ≤ U) (hP : 0 < P) (hQ : 0 < Q)
    (hp : m ≤ P*U) (hq : m ≤ Q*V) (hc : α^3*(U*V) ≤ 4*m) :
    Real.log m ≤ Real.log 4 + 3*Real.log α⁻¹ + Real.log P + Real.log Q := by
  have hpq := mul_le_mul hp hq hm.le (mul_nonneg hP.le hU)
  have hsq := mul_le_mul_of_nonneg_left hpq (pow_nonneg hα.le 3)
  have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg hP.le hQ.le)
  have hraw : m*(α^3*m) ≤ m*(4*(P*Q)) := by nlinarith only [hsq,hc']
  have hfin : m ≤ (4*(P*Q))/α^3 := by
    apply (le_div_iff₀ (pow_pos hα 3)).2
    simpa only [mul_comm m (α^3)] using le_of_mul_le_mul_left hraw hm
  have out := Real.log_le_log hm hfin
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_mul hP.ne' hQ.ne',
    Real.log_pow] at out
  rw [Real.log_inv]
  norm_num at out
  linarith

/-- The count alternative at density α on two terminal Bohr windows gives
the logarithmic terminal bound with explicit rank and radius terms. -/
theorem terminal_of_windows {G Γ Δ : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Γ] [Fintype Δ] {n : ℕ} [NeZero n] (A : Finset G)
    (hfree : ThreeAPFree (A : Set G)) (χ : Γ → G →+ ZMod n) (ψ : Δ → G →+ ZMod n)
    (r : Γ → ℕ) (s : Δ → ℕ) {α ρ σ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hr : ∀ i, ρ*n ≤ (r i : ℝ)+1) (hs : ∀ i, σ*n ≤ (s i : ℝ)+1)
    (count : α^3*((R3.Bohr.window χ r).card : ℝ)*(R3.Bohr.window ψ s).card ≤
      4*(R3.CyclicExtremizer.progressions A).card) :
    Real.log (Fintype.card G) ≤ Real.log 4 + 3*Real.log α⁻¹ +
      Fintype.card Γ * Real.log (1+2/ρ) + Fintype.card Δ * Real.log (1+2/σ) := by
  have hm : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ha : (A.card : ℝ) ≤ Fintype.card G := by exact_mod_cast A.card_le_univ
  rw [CyclicExtremizer.count_progressions A hfree] at count
  have cardBound := count.trans (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_assoc] at cardBound
  have result := log_card_bound hm hα (by positivity)
    (pow_pos (by positivity) _) (pow_pos (by positivity) _)
    (ambient_le_window χ r hρ hr) (ambient_le_window ψ s hσ hs) cardBound
  simpa only [Real.log_pow] using result

end R3.TerminalBohrCount
