import R3.UniformRichStep
import R3.RealAdaptiveWalk

/-! A single translated mass supplied by a physical posterior is precisely
the convolutional witness needed by the rich extraction. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def point (a : G) : G → ℝ := mask {a}

theorem point_right (p : G → ℝ) (a x : G) : conv p (point a) x = p (x-a) := by
  classical
  rw [conv_comm]
  simp [conv,point,mask,ite_mul]

theorem shift_to_middle (u q v : G → ℝ) (a x : G) :
    conv (conv u (conv q (point a))) v x = conv (conv u q) v (x-a) := by
  rw [←conv_assoc u q,conv_assoc (conv u q),conv_comm (point a) v,
    ←conv_assoc (conv u q),point_right]

variable {n : ℕ} [NeZero n]

/-- Convert the measured translate of the selected frame back into the
fixed-hit convolution. Geometry is passed through on that exact frame. -/
theorem frame_from_translate (X Y F : Finset (ZMod n)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (V : PhysicalChart.Frame n) (a : ZMod n)
    (hp : 1/8 ≤ ∑ x ∈ F, (((RealShiftLaw.uniform X hX).smooth (RealShiftLaw.uniform Y hY)).smooth
      (RealShiftLaw.uniform V.window V.window_nonempty)).val (x-a)) :
    ∃ ω : ZMod n → ℝ, (∀ x, 0 ≤ ω x) ∧ mass ω=1 ∧
      1/8 ≤ hit F (conv (conv (Bohr.uniform X) (conv (Bohr.uniform Y) ω)) (Bohr.uniform V.window)) := by
  refine ⟨point a,mask_nonneg _,by simp [point,mass_mask],?_⟩
  unfold hit
  simp_rw [shift_to_middle]
  rw [RealShiftLaw.smooth_val,RealShiftLaw.smooth_val] at hp
  change 1/8 ≤ ∑ x ∈ F, conv (Bohr.uniform V.window)
    (conv (Bohr.uniform Y) (Bohr.uniform X)) (x-a) at hp
  rw [conv_comm (Bohr.uniform Y),conv_comm (Bohr.uniform V.window)] at hp
  exact hp

/-- The exact selected-frame format returned by a Fourier sampler. -/
def translatedFrames (T N D F : Finset (ZMod n)) (B : ZMod n → ℝ)
    (k : ℕ) (Z U : ℝ) (pay : PhysicalChart.Frame n → Prop) : Prop :=
  ∀ X Y : Finset (ZMod n), ∀ hX : X.Nonempty, ∀ hY : Y.Nonempty,
    X ⊆ T → Y ⊆ supp B → 1/(X.card:ℝ) ≤ 16*(1/Z) →
    ((Y+D).card:ℝ)/Y.card ≤ 256*((T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z) →
    3/16 ≤ hit F (conv (Bohr.uniform X) (Bohr.uniform Y)) →
    ∃ V : PhysicalChart.Frame n, pay V ∧ ∃ a,
      1/8 ≤ ∑ y ∈ F, (((RealShiftLaw.uniform X hX).smooth (RealShiftLaw.uniform Y hY)).smooth
        (RealShiftLaw.uniform V.window V.window_nonempty)).val (y-a)

theorem trial_of_translated (T N D F : Finset (ZMod n)) (B : ZMod n → ℝ) (k : ℕ)
    (Z U : ℝ) (window : (ZMod n → ℝ) → Prop) (pay : PhysicalChart.Frame n → Prop)
    (pays : ∀ V, pay V → window (normalize (mask V.window)))
    (actual : translatedFrames T N D F B k Z U pay) : Trial T N D F B k Z U window := by
  intro X Y hX hY xT yB cx cy hit
  obtain ⟨V,fee,a,translated⟩ := actual X Y hX hY xT yB cx cy hit
  obtain ⟨ω,hp,hm,ret⟩ := frame_from_translate X Y F hX hY V a translated
  have geometry := pays V fee
  rw [uniform_eq] at geometry
  exact ⟨Bohr.uniform V.window,ω,geometry,uniform_nonnegative _,mass_uniform _ V.window_nonempty,
    PeakRestriction.Frame.reflect_uniform V,hp,hm,ret⟩

end R3.UniformRichLens
