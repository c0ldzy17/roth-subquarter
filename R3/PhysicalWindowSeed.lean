import R3.SparseSeedBudget
import R3.LocalSeedExtract

/-! Complete local first sift on fixed physical windows. The central midpoint
restriction supplies the moment order and the wide source supplies the
density paid by each sample. Both depend on the old relative density. -/

open scoped BigOperators
open Finset R3.RichExtraction R3.Unbalancing R3.FirstCompanionExtract R3.LocalSiftTable
open R3.SparsePositiveSeed R3.LocalSeedExtract

namespace R3.PhysicalWindowSeed
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private theorem adjust_volume (A C E : Finset G) (hE : E.Nonempty) {W : ℝ} (hW : 0<W)
    (wide : (E.card:ℝ)≤(65/64:ℝ)*W) (p : ℕ)
    (high : (9/8:ℝ)^p≤∑ d,autocorr (law C) d*(signal E.card A d)^p) :
    (11/10:ℝ)^p≤MixedMoment.moment (autocorr (law C)) (signal W A) p := by
  let t := (E.card:ℝ)/W
  have ht : 0<t := div_pos (Nat.cast_pos.mpr hE.card_pos) hW
  have hw : t≤65/64 := (div_le_iff₀ hW).mpr wide
  have eq (d : G) : signal E.card A d=t*signal W A d := by
    dsimp [signal,t]
    field_simp [hW.ne']
  have frac : t*(11/10:ℝ)≤9/8 := by linarith
  have hi := (pow_le_pow_left₀ (by positivity : 0≤t*(11/10:ℝ)) frac p).trans high
  simp only [eq,mul_pow] at hi
  have rid : (∑ d,autocorr (law C) d*(t^p*(signal W A d)^p)) =
      t^p*MixedMoment.moment (autocorr (law C)) (signal W A) p := by
    rw [MixedMoment.moment,mul_sum]
    exact sum_congr rfl (fun d _ => by ring)
  rw [rid] at hi
  exact (mul_le_mul_iff_of_pos_left (pow_pos ht p)).mp hi

theorem companion (A E T C P : Finset G) (W α : ℝ) (hA : A.Nonempty) (hE : E.Nonempty)
    (hT : T.Nonempty) (hC : C.Nonempty) (hP : P.Nonempty) (ha : 0<α) (ha1 : α≤1)
    (hW : 0<W) (hf : ThreeAPFree (A : Set G)) (hTA : T⊆A)
    (large : 2*(E.card:ℝ)≤(A.card:ℝ)^2) (wide : (E.card:ℝ)≤(65/64:ℝ)*W)
    (source : (α/2)*W≤A.card) (middle : (P.card:ℝ)≤(2/α)*(T.card:ℝ))
    (cover : ∀ a∈T,∀ x∈A,a+a-x∈E)
    (fit : ∀ a∈T,∀ u∈C,∀ v∈C,a+a-(u+v)∈P)
    (shifts : ∀ u∈C,∀ v∈C,∀ x∈A,x-(u-v)∈E ∧ x+(u-v)∈E) :
    ∃ I : Finset G, I.Nonempty ∧ I⊆C ∧
      Real.log ((C.card:ℝ)/I.card) ≤ 128*(2+Real.log (1/α))^2 ∧
      17/16 ≤ W*∑ z,(conv (law A) (law I) z)^2 := by
  let m := localHalfOrder P T
  have hm : 0<m := by dsimp [m,localHalfOrder]; omega
  have high := positive_at hA hE hf hTA hC hP large cover fit shifts m hm (localHalfOrder_spec hP hT)
  have raw := adjust_volume A C E hE hW wide _ high
  obtain ⟨v,hn,hd,score⟩ := extract hA hC hW (by omega : 0<16*m+1) raw
  let I := fiber A C v
  refine ⟨I,hn,fiber_subset A C v,?_,?_⟩
  · apply SparseSeedBudget.log_companion hT ha ha1 hW source (Nat.cast_pos.mpr hC.card_pos) middle hd
  · have hi : 0<(I.card:ℝ) := Nat.cast_pos.mpr hn.card_pos
    rw [conv_comm (law A) (law I),energy_score hA hn W]
    exact (le_div_iff₀ (sq_pos_of_pos hi)).mpr score

end R3.PhysicalWindowSeed
