import R3.PricedPosterior
import R3.WeightedWindow
import R3.PeakRestriction

/-! Rank of the protected spectrum of the actual stopped posterior. -/
open Finset
open scoped BigOperators
namespace R3.RealShiftLaw
open PhysicalChart AdaptiveEntropy
variable {n : ℕ} [NeZero n]

noncomputable def spectrumRank (I : ℝ) : ℕ := ⌈16*(I+Real.log 4)⌉₊

theorem spectrumRank_le {I : ℝ} (hI : 0≤I) :
    (spectrumRank I:ℝ) ≤ 16*(I+Real.log 4)+1 := by
  apply (Nat.ceil_lt_add_one _).le
  positivity

theorem riesz_dimension (S : Frame n) (p : Law (ZMod n)) (m : ℕ) {I : ℝ}
    (infoBound : relativeInfo (uniform S.window S.window_nonempty) p m ≤ I)
    (F : Finset (PhaseFrame.Char n))
    (hF : F ⊆ (LawFourier.detected (displacement (uniform S.window S.window_nonempty) p m)).image
      EntropyLevel.frequency) (hR : PhaseFrame.rieszBound S.window F) : F.card ≤ spectrumRank I := by
  classical
  let a := uniform S.window S.window_nonempty
  let k := displacement a p m
  have hu : (reflected a).val = Bohr.uniform S.window := PeakRestriction.Frame.reflect_uniform S
  have bound := physical_dimension a p m (fun χ : ↥F => χ.val) (η:=(1/2:ℝ))
    (by norm_num : 0<(4:ℝ)) (fun c hc => by
      rw [hu]
      have h := hR c hc
      rw [sum_coe_sort S.window (fun x => (S.window.card:ℝ)⁻¹ * ∏ χ : ↥F, (1+(c χ*(χ.val x:ℂ)).re))] at h
      simpa [Bohr.uniform,ite_mul,zero_mul] using h)
    (fun χ => by
      obtain ⟨r,hr,he⟩ := mem_image.mp (hF χ.property)
      change (1/2:ℝ)≤‖Bohr.coeff k.val χ.val‖
      rw [←he]
      exact (mem_filter.mp hr).2)
  rw [Fintype.card_coe] at bound
  have h := Nat.le_ceil (16*(I+Real.log 4))
  change (16*(I+Real.log 4):ℝ) ≤ (spectrumRank I:ℝ) at h
  exact_mod_cast (show (F.card:ℝ) ≤ (spectrumRank I:ℝ) by linarith only [h,infoBound,bound])

end R3.RealShiftLaw
