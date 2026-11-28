import R3.UniformRichStep

/-! Bounds on the actual mark and uniform input sets selected from a rich
integer moment. The Fourier horizon depends on the gap between the bin
deficit and its energy. -/
open Finset
open scoped BigOperators Pointwise
namespace R3.UniformRichLens
open RichExtraction RichRestart RichOrders
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem mark_card (T : Finset G) (B : G → ℝ) (k : ℕ) {W : ℝ}
    (hw : 0 < W) (ht : T.Nonempty) (hb : ∀ z, 0 ≤ B z) (mb : mass B = 1) :
    ((mark T B k W).card:ℝ) ≤ 2*W*Real.exp (-MixedMoment.energy W ((k:ℝ)+1)
      (conv (normalize (mask T)) B)) := by
  classical
  let F := mark T B k W
  let A := MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)
  have p : (F.card:ℝ)*level k T B W ≤ (T.card:ℝ) := calc
    _ = ∑ z ∈ F, level k T B W := by simp
    _ ≤ ∑ z ∈ F, conv (mask T) B z := sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ mass (conv (mask T) B) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => conv_nonneg (mask_nonneg T) hb x)
    _ = T.card := by rw [mass_conv,mass_mask,mb,mul_one]
  have mt : 0 < (T.card:ℝ) := by exact_mod_cast ht.card_pos
  change (F.card:ℝ)*((T.card:ℝ)*Real.exp A/(2*W)) ≤ (T.card:ℝ) at p
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at p
  change (F.card:ℝ) ≤ 2*W*Real.exp (-A)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  apply (mul_le_mul_iff_right₀ mt).mp
  nlinarith only [p]

/-- Ratio governing the Fourier algebra norm of the genuine signal
u_X against the mark. It uses the energy of this bin at its chosen order. -/
theorem mark_ratio (T X : Finset G) (B : G → ℝ) (k : ℕ) {W : ℝ}
    (hk : 1 ≤ k) (hw : 0 < W) (ht : T.Nonempty) (hx : X.Nonempty)
    (hb : ∀ z, 0 ≤ B z) (mb : mass B=1)
    (cx : 1/(X.card:ℝ) ≤ 16*(1/partition k T B)) :
    ((mark T B k W).card:ℝ)/X.card ≤
      32*Real.exp (((k:ℝ)+1)*(Real.log (W/(T.card:ℝ))-
        MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B))) := by
  let Z := partition k T B
  let b := Real.log (W/(T.card:ℝ))
  let A := MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)
  let F := mark T B k W
  have mt : 0 < (T.card:ℝ) := by exact_mod_cast ht.card_pos
  have zp : 0 < Z := partition_pos k T B ht hb mb
  have eq : (T.card:ℝ) = W*Real.exp (-b) := by
    rw [Real.exp_neg, Real.exp_log (div_pos hw mt)]
    field_simp [hw.ne',mt.ne']
  have zexp : Z = W*Real.exp ((k:ℝ)*A-((k:ℝ)+1)*b) :=
    partition_exp hk mt hw zp rfl (integer_energy k T B hw) eq
  have cm : (F.card:ℝ) ≤ 2*W*Real.exp (-A) := mark_card T B k hw ht hb mb
  change (F.card:ℝ)/X.card ≤ 32*Real.exp (((k:ℝ)+1)*(b-A))
  calc
    _ = (F.card:ℝ)*(1/(X.card:ℝ)) := by ring
    _ ≤ (2*W*Real.exp (-A))*(16*(1/Z)) := mul_le_mul cm cx
      (one_div_nonneg.mpr (Nat.cast_nonneg _)) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    _ = _ := by
      rw [zexp,show ((k:ℝ)+1)*(b-A) = -A-((k:ℝ)*A-((k:ℝ)+1)*b) by ring, Real.exp_sub (-A) ((k:ℝ)*A-((k:ℝ)+1)*b)]
      field_simp [hw.ne'] <;> norm_num

/-- The input entropy prices of any selected uniform trial. The source
price allows an arbitrary enlargement with a measured volume bound. -/
theorem trial_cost_logs (T N D X Y E : Finset G) (k : ℕ) {U W Z M C : ℝ}
    (hT : T.Nonempty) (hN : N.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hE : (X+E).Nonempty) (hD : (Y+D).Nonempty)
    (hu : 0 < U) (hw : 0 < W) (hz : 0 < Z) (hc : 0 < C)
    (hM : M = Z*W^k/(T.card:ℝ)^(k+1))
    (volume : ((X+E).card:ℝ) ≤ C*W)
    (cx : 1/(X.card:ℝ) ≤ 16*(1/Z))
    (cy : ((Y+D).card:ℝ)/Y.card ≤ 256*((T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z)) :
    Real.log (((X+E).card:ℝ)/X.card) ≤
      Real.log C+Real.log 16+((k:ℝ)+1)*Real.log (W/(T.card:ℝ))-Real.log M ∧
    Real.log (((Y+D).card:ℝ)/Y.card) ≤
      2*Real.log 16+(k:ℝ)*Real.log (W/(T.card:ℝ))+
        ((k:ℝ)+1)*Real.log ((N.card:ℝ)*U)-Real.log M := by
  have mt : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have mn : 0 < (N.card:ℝ) := by exact_mod_cast hN.card_pos
  have mx : 0 < (X.card:ℝ) := by exact_mod_cast hX.card_pos
  have my : 0 < (Y.card:ℝ) := by exact_mod_cast hY.card_pos
  have me : 0 < ((X+E).card:ℝ) := by exact_mod_cast hE.card_pos
  have md : 0 < ((Y+D).card:ℝ) := by exact_mod_cast hD.card_pos
  obtain ⟨inner,outer⟩ := selected_cost_logs k mt hw hz mn hu hM
  constructor
  · have lim : ((X+E).card:ℝ)/X.card ≤ C*(16*W/Z) := calc
      _ = ((X+E).card:ℝ)*(1/(X.card:ℝ)) := by ring
      _ ≤ (C*W)*(16*(1/Z)) := mul_le_mul volume cx (by positivity) (by positivity)
      _ = _ := by ring
    have l := Real.log_le_log (div_pos me mx) lim
    rw [Real.log_mul hc.ne' (by positivity),inner] at l
    linarith
  · let L := (T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z
    have lm : 0 < L := by dsimp [L]; positivity
    change _ ≤ 256*L at cy
    have l := Real.log_le_log (div_pos md my) cy
    rw [show (256:ℝ)*L = 16*(16*L) by ring,Real.log_mul (by norm_num) (by positivity)] at l
    change Real.log (16*L)=_ at outer
    rw [outer] at l
    linarith

end R3.UniformRichLens
