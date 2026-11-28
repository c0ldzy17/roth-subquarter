import R3.ProtectedSpectrum
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A short physical refinement annihilating the detected frequencies

Starting from any protected sampler anchor, a relative dimension bound
on its spectrum gives an explicit-rank, explicit-radius physical frame.
-/

open Finset
namespace R3.PhaseFrame
open PhysicalChart (Frame)
variable {n : ℕ} [NeZero n]

noncomputable def newRadius (ν : ℝ) (R : ℕ) : ℝ := ν/(8*Real.pi*(R+1))

/-- Annihilate all detected frequencies while paying only the certified
relative dimension. The parent has already been chosen as sampling anchor;
in particular the rank bound R can be obtained after the sampling procedure. -/
theorem short_frame (S : Frame n) (hs : DensePhysical.Protected S) (R : ℕ)
    (Δ : Finset (ZMod n)) {ν : ℝ} (hp : 0 < ν)
    (dimension : ∀ F ⊆ Δ.image EntropyLevel.frequency, rieszBound S.window F → F.card ≤ R) :
    ∃ V : Frame n, V.rank ≤ S.rank+R ∧ V.window ⊆ S.window ∧
      V.radius = min (S.radius/(divisor S.rank R ν:ℝ)) (newRadius ν R) ∧
      ∀ b ∈ V.window, ∀ r ∈ Δ, ‖Bernstein.phase r b-1‖ ≤ ν := by
  classical
  obtain ⟨T,U,core,ht,hu,rank,sub,rad,flat,control⟩ := protected_bands S hs R hp
  obtain ⟨F,orig,bound,span⟩ := short_span _ T U ht hu R _ flat dimension
  let e : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (α := ↥F) (by simp)).symm
  have pick (i : Fin F.card) : ∃ r ∈ Δ, EntropyLevel.frequency r=(e i).val :=
    mem_image.mp (orig (e i).property)
  let r := fun i => (pick i).choose
  have chosen i : EntropyLevel.frequency (r i)=(e i).val := (pick i).choose_spec.2
  have rp : 0 < newRadius ν R := by unfold newRadius; positivity
  let V := extend core r _ rp
  refine ⟨V,?_,(extend_subset core r rp).trans sub,?_,?_⟩
  · change core.rank+F.card ≤ S.rank+R
    omega
  · change min core.radius _ = _
    rw [rad]
  · intro b hb r0 h0
    have old := extend_subset core r rp hb
    have coords (χ : Char n) (hχ : χ ∈ F) : errorAt b χ ≤ 2*Real.pi*newRadius ν R := by
      let i := e.symm ⟨χ,hχ⟩
      have ei : (e i).val = χ := congrArg Subtype.val (e.apply_symm_apply _)
      rw [←ei,←chosen i]
      exact extend_phase core r rp hb i
    have a := of_nearSpan (halfBand T) F b (show 0 ≤ 2*Real.pi*newRadius ν R by positivity)
      (control b old) coords (span (EntropyLevel.frequency r0) (mem_image_of_mem _ h0))
    change errorAt b (EntropyLevel.frequency r0) ≤ ν
    apply a.trans
    have den : 0 < 8*Real.pi*((R:ℝ)+1) := by positivity
    have sh : 2*Real.pi*newRadius ν R = ν/(4*((R:ℝ)+1)) := by
      dsimp [newRadius]; field_simp; ring
    rw [sh,←mul_div_assoc,add_comm,←le_sub_iff_add_le]
    rw [div_le_iff₀ (by positivity)]
    have hfr : (F.card:ℝ) ≤ R := by exact_mod_cast bound
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hfr)]

omit [NeZero n] in
/-- A simple single-factor lower bound on the certified radius, suited for
the subsequent logarithmic radius bookkeeping. -/
theorem short_frame_radius (S : Frame n) (R : ℕ) {ν : ℝ} (hp : 0 < ν) (h1 : ν ≤ 1) :
    S.radius*ν/(8*Real.pi*((R:ℝ)+1)*(divisor S.rank R ν:ℝ)) ≤
      min (S.radius/(divisor S.rank R ν:ℝ)) (newRadius ν R) := by
  let D : ℝ := divisor S.rank R ν
  let A : ℝ := 8*Real.pi*((R:ℝ)+1)
  have d1 : 1 ≤ D := by
    change (1:ℝ) ≤ (divisor S.rank R ν : ℝ)
    exact_mod_cast (show 1 ≤ divisor S.rank R ν by have := divisor_pos S.rank R hp; omega)
  have a1 : 1 ≤ A := by
    dsimp [A]
    nlinarith [Real.pi_gt_three,mul_nonneg Real.pi_pos.le (Nat.cast_nonneg R)]
  change S.radius*ν/(A*D) ≤ min (S.radius/D) (ν/A)
  rw [le_min_iff]
  have dpos : 0 < D := by linarith
  have apos : 0 < A := by linarith
  constructor
  · rw [div_le_div_iff₀ (mul_pos apos dpos) dpos]
    have h := mul_le_mul_of_nonneg_left (h1.trans a1) S.radius_pos.le
    nlinarith [mul_le_mul_of_nonneg_right h dpos.le]
  · rw [div_le_div_iff₀ (mul_pos apos dpos) apos]
    have h := mul_le_mul_of_nonneg_right (S.radius_le.trans d1) hp.le
    nlinarith [mul_le_mul_of_nonneg_right h apos.le]

end R3.PhaseFrame
