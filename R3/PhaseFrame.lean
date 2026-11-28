import R3.PosteriorCutoff
import R3.PhysicalChart

/-! # Appending a short list of cyclic phase constraints to a physical chart

The original coordinates and their integer widths are retained. Added
characters have integer width floor(ρn). A signed span modulo a small
frequency neighbourhood then controls every target phase on this frame.
-/
open Finset
namespace R3.PhaseFrame
open PhysicalChart (Frame)

variable {n : ℕ} [NeZero n]
abbrev Char (n : ℕ) := Bohr.Ch (ZMod n)

/-- Chordal phase error of a character at a shift. -/
noncomputable def errorAt (b : ZMod n) (t : Char n) : ℝ := ‖(t b : ℂ)-1‖

omit [NeZero n] in
private theorem error_add (b : ZMod n) (χ ψ : Char n) :
    errorAt b (χ+ψ) ≤ errorAt b χ + errorAt b ψ := by
  unfold errorAt
  rw [AddChar.add_apply, Circle.coe_mul]
  calc
    _ = ‖((χ b:ℂ)-1)*(ψ b:ℂ)+((ψ b:ℂ)-1)‖ := by congr 1; ring
    _ ≤ ‖((χ b:ℂ)-1)*(ψ b:ℂ)‖ + ‖(ψ b:ℂ)-1‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul,Circle.norm_coe,mul_one]

omit [NeZero n] in
private theorem error_neg (b : ZMod n) (χ : Char n) :
    errorAt b (-χ) = errorAt b χ := by
  unfold errorAt
  rw [AddChar.neg_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  have h : (starRingEnd ℂ) (χ b:ℂ)-1 = (starRingEnd ℂ) ((χ b:ℂ)-1) := by simp
  rw [h,Complex.norm_conj]

omit [NeZero n] in
private theorem error_sum (b : ZMod n) (P : Finset (Char n)) :
    errorAt b (∑ c ∈ P,c) ≤ ∑ c ∈ P,errorAt b c := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [errorAt,AddChar.zero_apply]
  | @insert c P hc ih =>
    simp only [sum_insert hc]
    exact (error_add _ _ _).trans (add_le_add_right ih _)

omit [NeZero n] in
/-- A uniform bound on the individual generator errors passes through the
signed span, including its offset character. -/
theorem of_nearSpan (Ω : Set (Char n)) (F : Finset (Char n)) (b : ZMod n)
    {e δ : ℝ} (he : 0 ≤ e) (base : ∀ c ∈ Ω, errorAt b c ≤ δ)
    (gen : ∀ c ∈ F, errorAt b c ≤ e) {t : Char n} (ht : Bohr.nearSpan Ω F t) :
    errorAt b t ≤ δ + 2 * F.card * e := by
  classical
  obtain ⟨c,hc,P,hP,Q,hQ,rfl⟩ := ht
  have bound (F' : Finset (Char n)) (hf : F' ⊆ F) :
      errorAt b (∑ d ∈ F',d) ≤ F.card*e := by
    have cmp := sum_le_sum (s := F') (fun d hd => gen d (hf hd))
    apply (error_sum b F').trans
    apply cmp.trans
    simpa using mul_le_mul_of_nonneg_right
      (show (F'.card:ℝ) ≤ F.card by exact_mod_cast card_le_card hf) he
  rw [sub_eq_add_neg]
  have q := error_add b (c+∑ d ∈ P,d) (-(∑ d ∈ Q,d))
  rw [error_neg] at q
  linarith [q,error_add b c (∑ d ∈ P,d),base c hc,bound P hP,bound Q hQ]

/-- An ordinary rank-sum Bohr chart with the old coordinates first. -/
noncomputable def extend (B : Frame n) {s : ℕ} (r : Fin s → ZMod n)
    (ρ : ℝ) (hρ : 0 < ρ) : Frame n where
  rank := B.rank+s
  freq := Fin.append B.freq (fun i => AddMonoidHom.mulLeft (r i))
  width := Fin.append B.width (fun _ => ⌊ρ*n⌋₊)
  radius := min B.radius ρ
  radius_pos := lt_min B.radius_pos hρ
  radius_le := (min_le_left _ _).trans B.radius_le
  fits := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (B.fits i)
    · rw [Fin.append_right]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans (Nat.lt_floor_add_one _).le

theorem extend_subset (B : Frame n) {s : ℕ} (r : Fin s → ZMod n) {ρ : ℝ}
    (hρ : 0 < ρ) : (extend B r ρ hρ).window ⊆ B.window := by
  intro b hb
  apply Bohr.mem_window.mpr
  intro i
  have h := Bohr.mem_window.mp hb (Fin.castAdd s i)
  simpa [extend,Fin.append_left] using h

theorem extend_phase (B : Frame n) {s : ℕ} (r : Fin s → ZMod n) {ρ : ℝ}
    (hρ : 0 < ρ) {b : ZMod n} (hb : b ∈ (extend B r ρ hρ).window) (i : Fin s) :
    errorAt b (EntropyLevel.frequency (r i)) ≤ 2*Real.pi*ρ := by
  have hr := Bohr.mem_window.mp hb (Fin.natAdd B.rank i)
  simp only [extend,Fin.append_right] at hr
  change Bohr.Fits ⌊ρ*n⌋₊ (r i*b) at hr
  obtain ⟨z,hz,hlo,hhi⟩ := hr
  have zi : |(z:ℝ)| ≤ ⌊ρ*n⌋₊ := abs_le.mpr ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  have zn := zi.trans (Nat.floor_le (by positivity : 0 ≤ ρ*(n:ℝ)))
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hu := CyclicCutoff.phase_upper (q := n) z
  have id : Bernstein.phase (z:ZMod n) 1 = (EntropyLevel.frequency (r i) b:ℂ) := by
    rw [hz]; simp [Bernstein.phase,EntropyLevel.frequency,ZMod.stdAddChar_apply]
  rw [id] at hu
  apply hu.trans
  rw [div_le_iff₀ hn]
  nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr zn)]

end R3.PhaseFrame
