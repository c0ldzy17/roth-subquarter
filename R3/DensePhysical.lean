import R3.DenseTerminal
import R3.PhysicalChart

/-! A uniform arithmetic terminal exit from an actual positive-density chart.
The volume comparison is independent of the Roth length selected for the
density threshold. -/

namespace R3.DensePhysical

open PhysicalChart (Frame State)
open ReachableArithmetic (Terminal)

variable {n : ℕ} [NeZero n]

/-- Only a single outer dilation at relative scale about 1/(1024d) needs
protection. This is an explicit finite predicate on the parent frame. -/
def Protected (B : Frame n) : Prop :=
  (Bohr.window B.freq (fun i => B.width i + B.width i / (1024 * (B.rank + 2)))).card ≤
    2 * B.window.card

private theorem divide_width (r H : ℕ) (hH : 0 < H) :
    r+1 ≤ H*(r/H+1) := by
  have hm := Nat.mod_lt r hH
  have hdiv := Nat.mod_add_div r H
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A single explicit terminal coefficient works for every ambient group and
every protected physical chart at the chosen lower relative density. -/
theorem terminal_of_dense (s : State n) {α L : ℝ} {m : ℕ} (hm : 0<m)
    (length : 2*(rothNumberNat m:ℝ) < α*m) (hL : 1 ≤ L)
    (density : α ≤ s.density) (protectedVolume : Protected s.frame) :
    Terminal s.profile L (2*Real.log m + Real.log (1+2048*(m:ℝ))+2) (Real.log n) := by
  let B := s.frame
  let H : ℕ := m*(1024*(B.rank+2))
  let r (i : Fin B.rank) := B.width i / H
  have hH : 0<H := by dsimp [H]; positivity
  have hHreal : (0:ℝ)<H := by exact_mod_cast hH
  have incl (i : Fin B.rank) : m*r i ≤ B.width i / (1024*(B.rank+2)) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*(B.rank+2))).mpr
    have h := Nat.div_mul_le_self (B.width i) H
    simpa [r, H, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have protect : (Bohr.window B.freq (fun i => B.width i + m*r i)).card ≤ 2*B.window.card :=
    (Finset.card_le_card (Bohr.mono _ (fun i => Nat.add_le_add_left (incl i) _))).trans protectedVolume
  have dens : α*B.window.card ≤ s.A.card :=
    (le_div_iff₀ (by exact_mod_cast B.window_nonempty.card_pos : (0:ℝ)<B.window.card)).mp density
  have cardThin := DenseTerminal.bohr_narrow_card B.freq B.width r s.A s.contained s.free length dens protect
  have thinRadius : 0 < B.radius/(H:ℝ) := div_pos B.radius_pos hHreal
  have fit (i : Fin B.rank) : (B.radius/(H:ℝ))*n ≤ (r i:ℝ)+1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hHreal).mpr
    have a := divide_width (B.width i) H hH
    have a' : (B.width i:ℝ)+1 ≤ H*((r i:ℝ)+1) := by exact_mod_cast a
    simpa only [mul_comm (H:ℝ)] using (B.fits i).trans a'
  have geometry := TerminalBohrCount.ambient_le_window B.freq r thinRadius fit
  rw [ZMod.card, Fintype.card_fin] at geometry
  have cardR : ((Bohr.window B.freq r).card:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast cardThin
  let fee := 1+2/(B.radius/(H:ℝ))
  have feePos : 0<fee := by dsimp [fee]; positivity
  have ambient : (n:ℝ) ≤ fee^B.rank * (m:ℝ)^2 :=
    geometry.trans (mul_le_mul_of_nonneg_left cardR (pow_nonneg feePos.le _))
  have npos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have mpos : (0:ℝ)<m := by exact_mod_cast hm
  have mOne : (1:ℝ)≤m := by exact_mod_cast hm
  have logm := Real.log_nonneg mOne
  have raw := Real.log_le_log npos ambient
  rw [Real.log_mul (pow_pos feePos _).ne' (pow_pos mpos _).ne', Real.log_pow, Real.log_pow] at raw
  let z := (2+(B.rank:ℝ))/B.radius
  have z1 : 1≤z := by
    apply (one_le_div B.radius_pos).2
    linarith [B.radius_le, (Nat.cast_nonneg B.rank : (0:ℝ) ≤ B.rank)]
  have hz : 0<z := by linarith
  have zlog := Real.log_nonneg z1
  have fbd : fee ≤ (1+2048*(m:ℝ))*z := by
    dsimp [fee, z, H]
    push_cast
    rw [div_div_eq_mul_div, mul_div_assoc']
    apply (le_div_iff₀ B.radius_pos).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ B.radius_pos.ne']
    nlinarith only [B.radius_le, (Nat.cast_nonneg B.rank : (0:ℝ) ≤ B.rank)]
  have coefPos : 0 < 1+2048*(m:ℝ) := by positivity
  have lf := Real.log_le_log feePos fbd
  rw [Real.log_mul coefPos.ne' hz.ne'] at lf
  have lc : 0 ≤ Real.log (1+2048*(m:ℝ)) := Real.log_nonneg (by linarith)
  let C := 2*Real.log (m:ℝ) + Real.log (1+2048*(m:ℝ)) + 2
  have c1 : 1 ≤ C := by dsimp [C]; linarith
  have c0 : Real.log (1+2048*(m:ℝ)) ≤ C := by dsimp [C]; linarith
  have total : Real.log fee ≤ C*(1+Real.log z) := by
    have := mul_le_mul_of_nonneg_right c1 zlog
    linarith
  have base : 2*Real.log (m:ℝ) ≤ C*L := by
    have a := mul_le_mul_of_nonneg_left hL (zero_le_one.trans c1)
    dsimp [C] at *
    linarith
  change Real.log (n:ℝ) ≤ C*L+C*((B.rank:ℝ)*(1+Real.log z))
  push_cast at raw
  nlinarith only [raw, base, mul_le_mul_of_nonneg_left total (Nat.cast_nonneg B.rank)]

theorem uniform_terminal {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (s : State n) (L : ℝ),
      1 ≤ L → α ≤ s.density → Protected s.frame → Terminal s.profile L C (Real.log n) := by
  obtain ⟨m, hm, length⟩ := DenseTerminal.exists_length hα
  refine ⟨2*Real.log m+Real.log (1+2048*(m:ℝ))+2, ?_, ?_⟩
  · have a := Real.log_nonneg (by exact_mod_cast hm : (1:ℝ)≤m)
    have b := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)] : 1 ≤ 1+2048*(m:ℝ))
    linarith
  · intro n _ s L hL hd hV
    exact terminal_of_dense s hm length hL hd hV

end R3.DensePhysical
