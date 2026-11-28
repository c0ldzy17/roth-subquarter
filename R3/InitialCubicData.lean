import R3.CubicEscape
import R3.SparseFirstLevel
import R3.SampleGeometryCost
import R3.ModerateEnvelope
import R3.ActualRichWidth

/-! The two alternatives of the cubic escape on the actual first physical seed. -/
open Finset
open scoped BigOperators Pointwise
namespace R3.InitialCubic
open PhysicalChart RichExtraction UniformRichLens RichOrders SampleGeometryCost
open SparseFirstLevel (Entry)
variable {N : ℕ} {s : State (2*N+1)}

noncomputable def wide (E : Entry s) := seedState E.seed
noncomputable def size (E : Entry s) : ℝ := (wide E).frame.window.card
noncomputable def source (E : Entry s) := RealShiftLaw.uniform (wide E).A (wide E).live
noncomputable def noise (E : Entry s) := RealShiftLaw.uniform E.I E.live
noncomputable def pair (E : Entry s) := (source E).smooth (noise E)
noncomputable def carrier (E : Entry s) := E.seed.layout.sample
noncomputable def outer (E : Entry s) := RichAnchor.translate 0 (FinePhysicalShell.enlarged (carrier E))
noncomputable def ucap (E : Entry s) : ℝ := (E.I.card:ℝ)⁻¹
noncomputable def bin (E : Entry s) : ℝ := Real.log (size E/(wide E).A.card)

theorem size_pos (E : Entry s) : 0<size E := by unfold size; exact_mod_cast (wide E).frame.window_nonempty.card_pos
theorem ucap_pos (E : Entry s) : 0<ucap E := inv_pos.mpr (by exact_mod_cast E.live.card_pos)

theorem pair_val (E : Entry s) : (pair E).val =
    conv (normalize (mask (wide E).A)) (noise E).val := by
  rw [RichPhysical.uniform_mask, conv_comm]
  rfl

theorem alternatives (E : Entry s) :
    (∃ H : Finset (ZMod (2*N+1)), H.Nonempty ∧ (∀ x∈H,(33/32:ℝ)≤size E*(pair E).val x) ∧
      1/4194304 ≤ ∑ x∈H,(pair E).val x) ∨
      Real.log 64 ≤ MixedMoment.energy (size E) 3 (conv (normalize (mask (wide E).A)) (noise E).val) := by
  have he := E.energy
  change (17/16:ℝ) ≤ size E * ∑ z, (conv (normalize (mask (wide E).A)) (normalize (mask E.I)) z)^2 at he
  rw [RichPhysical.uniform_mask E.I] at he
  have h := CubicEscape.dichotomy (pair E) (size_pos E) (by rw [pair_val]; exact he)
  rwa [pair_val E] at h ⊢

theorem bin_bounds (E : Entry s) : 0≤bin E ∧ bin E≤2+s.profile.deficit := by
  have asize : 0<((wide E).A.card:ℝ) := by exact_mod_cast (wide E).live.card_pos
  have eq : bin E = Real.log (wide E).density⁻¹ := by simp [bin,size,State.density,inv_div]
  rw [eq]
  have den := (wide E).density_pos
  have hret := seed_retained E.seed
  change (1-1/4096:ℝ)*s.density ≤ (wide E).density at hret
  have le : (wide E).density⁻¹ ≤ (2:ℝ)*s.density⁻¹ := by
    rw [←one_div,←one_div, mul_one_div, div_le_div_iff₀ den s.density_pos]
    nlinarith only [hret,s.density_pos]
  constructor
  · exact Real.log_nonneg ((one_le_inv₀ den).2 (wide E).density_le_one)
  · have lg := Real.log_le_log (inv_pos.mpr den) le
    rw [Real.log_mul (by norm_num) (inv_ne_zero s.density_pos.ne')] at lg
    change _ ≤ 2+Real.log s.density⁻¹
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]

theorem outer_pos (E : Entry s) : (outer E).Nonempty := by
  refine ⟨0,RichAnchor.mem_translate.mpr ?_⟩
  rw [sub_self]
  exact Bohr.zero_mem _ _

theorem cap_noise (E : Entry s) (x) : (noise E).val x ≤ ucap E := by
  classical
  simp only [noise,RealShiftLaw.uniform,Bohr.uniform,ucap]
  split
  · exact le_rfl
  · positivity

theorem source_volume (E : Entry s) :
    (((wide E).A+RichAnchor.buffer (carrier E)).card:ℝ) ≤ 2*size E := by
  have sub := ModerateTrial.source_box E.seed.layout (wide E).A (wide E).contained
  have hh := E.seed.layout.wide.fine_out.1
  have sc : (((wide E).A+RichAnchor.buffer (carrier E)).card:ℝ) ≤
      (FinePhysicalShell.enlarged E.seed.layout.wide.out).card := by exact_mod_cast card_le_card sub
  change ((FinePhysicalShell.enlarged E.seed.layout.wide.out).card:ℝ) ≤ (1+1/100000:ℝ)*size E at hh
  linarith [size_pos E]

theorem outer_cost (E : Entry s) :
    Real.log ((outer E).card*ucap E) ≤ 129*(2+s.profile.deficit)^2 := by
  have fine := RichAnchor.translated_volume (carrier E) 0 (sample_fine E.seed.layout)
  change ((outer E).card:ℝ) ≤ (1+1/100000:ℝ)*(carrier E).window.card at fine
  have cp : 0<((carrier E).window.card:ℝ) := by exact_mod_cast (carrier E).window_nonempty.card_pos
  have vol : ((outer E).card:ℝ)≤2*(carrier E).window.card := by linarith
  have op : 0<((outer E).card:ℝ) := by exact_mod_cast (outer_pos E).card_pos
  have c := mul_le_mul_of_nonneg_right vol (ucap_pos E).le
  have lc := Real.log_le_log (mul_pos op (ucap_pos E)) c
  rw [mul_assoc,Real.log_mul (by norm_num) (mul_pos cp (ucap_pos E)).ne'] at lc
  have h := E.cost
  change Real.log (((carrier E).window.card:ℝ)/E.I.card)≤128*(2+s.profile.deficit)^2 at h
  rw [div_eq_mul_inv] at h
  change Real.log ((carrier E).window.card*ucap E)≤_ at h
  nlinarith [s.profile.deficit_nonneg, Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)),
    sq_nonneg s.profile.deficit]

theorem support_noise (E : Entry s) :
    supp (noise E).val ⊆ RichAnchor.translate 0 (carrier E).window := by
  intro x hx
  apply RichAnchor.mem_translate.mpr
  rw [sub_zero]
  exact E.inside (RealShiftLaw.uniform_supported E.I E.live x (mem_filter.mp hx).2.ne')

end R3.InitialCubic
