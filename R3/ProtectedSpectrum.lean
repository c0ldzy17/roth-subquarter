import R3.RelativeWindow
import R3.HalfProtected

/-! # A protected anchor supplies both geometric spectral inputs

The smaller smoothing set T is chosen from a single pencil. Its half
spectrum is controlled on a physically specified core frame, while the
(R+1)-fold Minkowski growth required by the Riesz certificate fits inside
the protected single dilation of the original anchor.
-/
open Finset
namespace R3.PhaseFrame
open PhysicalChart (Frame)
variable {n : ℕ} [NeZero n]

noncomputable def length (d : ℕ) (ν : ℝ) : ℕ := ⌈40/ν⌉₊*(d+1)
noncomputable def divisor (d R : ℕ) (ν : ℝ) : ℕ :=
  (1024*(d+2))*((R+1)*(3*length d ν))

private theorem length_pos (d : ℕ) {ν : ℝ} (hp : 0 < ν) : 0 < length d ν := by
  dsimp [length]
  exact Nat.mul_pos (Nat.ceil_pos.mpr (by positivity)) (by omega)

theorem divisor_pos (d R : ℕ) {ν : ℝ} (hp : 0 < ν) : 0 < divisor d R ν := by
  dsimp [divisor]
  have hl := length_pos d hp
  positivity

private theorem div_width (x d : ℕ) (hd : 0<d) : x+1 ≤ d*(x/d+1) := by
  have a := Nat.mod_lt x hd
  have b := Nat.mod_add_div x d
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Given a protected physical anchor S, T,U and the core are computed
before reading any character from the detected spectrum. -/
theorem protected_bands (S : Frame n) (protect : DensePhysical.Protected S) (R : ℕ)
    {ν : ℝ} (hp : 0 < ν) :
    ∃ (T U : Finset (ZMod n)) (core : Frame n),
      T.Nonempty ∧ U.Nonempty ∧ core.rank = S.rank ∧ core.window ⊆ S.window ∧
      core.radius = S.radius / (divisor S.rank R ν : ℝ) ∧
      (∀ x ∈ S.window, (S.window.card:ℝ)⁻¹ ≤
        2*Bohr.smoothIter T (R+1) (Bohr.uniform U) x) ∧
      (∀ b ∈ core.window, ∀ χ ∈ halfBand T, errorAt b χ ≤ ν/2) := by
  classical
  let k := length S.rank ν
  let D0 := 1024*(S.rank+2)
  let D := divisor S.rank R ν
  let u := fun i => S.width i / D
  have kp : 0 < k := length_pos S.rank hp
  have dp : 0 < D := divisor_pos S.rank R hp
  have d0p : 0 < D0 := by dsimp [D0]; positivity
  have dr : 0 < (D:ℝ) := by exact_mod_cast dp
  let a : ℝ := 1+ν/8
  have hp' : 5 ≤ ((⌈40/ν⌉₊:ℕ):ℝ)*(ν/8) := by
    have c := (div_le_iff₀ hp).1 (Nat.le_ceil (40/ν))
    linarith
  have budget : (5:ℝ)^(Fintype.card (Fin S.rank)) < a^k := by
    simpa [a,k,length] using Bohr.regular_budget (show (0:ℝ) ≤ ν/8 by linarith) hp' S.rank
  obtain ⟨j,hj,band⟩ := Bohr.regular_band_half_spectrum (N := n) S.freq u
    (show 1 ≤ a by dsimp [a]; linarith) budget
  let t := fun i => (2*k+j)*u i
  let T := Bohr.window S.freq t
  let U := Bohr.window S.freq (fun i => S.width i+(R+1)*t i)
  have ht : T.Nonempty := ⟨0,Bohr.zero_mem _ _⟩
  have hu : U.Nonempty := ⟨0,Bohr.zero_mem _ _⟩
  have protected_width i : (R+1)*t i ≤ S.width i/D0 := by
    apply (Nat.le_div_iff_mul_le d0p).2
    have ij : 2*k+j ≤ 3*k := by omega
    have bound := Nat.mul_le_mul_left (R+1) (Nat.mul_le_mul_right (u i) ij)
    have bound' := Nat.mul_le_mul_right D0 bound
    have full := Nat.div_mul_le_self (S.width i) D
    change (R+1)*((2*k+j)*u i)*D0 ≤ S.width i
    apply bound'.trans
    simpa [D,divisor,D0,k,u,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using full
  have cardU : U.card ≤ 2 * S.window.card :=
    (card_le_card (Bohr.mono S.freq (fun i => Nat.add_le_add_left (protected_width i) _))).trans protect
  let core : Frame n := {
    rank := S.rank
    freq := S.freq
    width := u
    radius := S.radius/D
    radius_pos := div_pos S.radius_pos dr
    radius_le := (div_le_self S.radius_pos.le (by exact_mod_cast dp)).trans S.radius_le
    fits := by
      intro i
      rw [div_mul_eq_mul_div, div_le_iff₀ dr]
      have z := div_width (S.width i) D dp
      have rz : (S.width i:ℝ)+1 ≤ (D:ℝ)*((u i:ℝ)+1) := by exact_mod_cast z
      linarith [S.fits i] }
  refine ⟨T,U,core,ht,hu,rfl,Bohr.mono S.freq (fun i => Nat.div_le_self _ _),rfl,?_,?_⟩
  · intro x hx
    have eq := Bohr.iter_uniform_on_window S.freq t S.width (R+1) hx
    change Bohr.smoothIter T (R+1) (Bohr.uniform U) x = (U.card:ℝ)⁻¹ at eq
    rw [eq]
    have pS : 0 < (S.window.card:ℝ) := by exact_mod_cast S.window_nonempty.card_pos
    have pU : 0 < (U.card:ℝ) := by exact_mod_cast hu.card_pos
    have cmp : (U.card:ℝ) ≤ 2*S.window.card := by exact_mod_cast cardU
    rw [←one_div,←one_div,←mul_div_assoc]
    exact (div_le_div_iff₀ pS pU).2 (by linarith)
  · intro b hb χ hχ
    let ψ : AddChar (ZMod n) ℂ := Circle.coeHom.compAddChar χ
    have char : ∀ x, ψ x = (χ x:ℂ) := fun _ => rfl
    have large : (T.card:ℝ) ≤ 2*‖∑ x ∈ T,ψ x‖ := by
      change 1/2 ≤ ‖Bohr.coeff (Bohr.uniform T) χ‖ at hχ
      rw [Bohr.coeff_uniform,norm_div,Complex.norm_natCast] at hχ
      have pos : 0 < (T.card:ℝ) := by exact_mod_cast ht.card_pos
      have scaled := (le_div_iff₀ pos).1 hχ
      simp_rw [char]
      linarith
    change b ∈ Bohr.window S.freq u at hb
    have h1 : b ∈ Bohr.window S.freq (fun i => 1*u i) := by simpa only [one_mul] using hb
    have z := band 1 (by omega) b h1 ψ large
    change errorAt b χ ≤ 4*(a^1-1) at z
    dsimp [a] at z
    linarith

end R3.PhaseFrame
