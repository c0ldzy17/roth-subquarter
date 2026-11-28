import R3.RichAnchor
import R3.RichCutoff
import R3.WeightedWindow

/-! Predetermine the horizon, the stopping entropies and the support budget
from the original integer rich bin, prior to choosing its uniform tests. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichOrders
open PhysicalChart (Frame)
variable {n : ℕ} [NeZero n]

noncomputable def gap (T : Finset (ZMod n)) (B : ZMod n → ℝ) (k : ℕ) (W : ℝ) : ℝ :=
  ((k:ℝ)+1)*(Real.log (W/(T.card:ℝ))-MixedMoment.energy W ((k:ℝ)+1)
    (conv (normalize (mask T)) B))

noncomputable def limitK (v : ℝ) : ℕ := WeightedWindow.cutoff (6*Real.exp (max 0 v)) (1/32)
noncomputable def batches (v : ℝ) : ℕ := Nat.clog 2 (limitK v)

/-- Simultaneous Fourier cutoff for every inner set meeting the rich
cardinality bound, computed as a single dyadic time before choosing S. -/
theorem dyadic_cutoff (T X : Finset (ZMod n)) (B : ZMod n → ℝ) (k : ℕ) {W : ℝ}
    (hk : 1 ≤ k) (hw : 0 < W) (ht : T.Nonempty) (hx : X.Nonempty) (hb : ∀ z, 0≤B z)
    (mb : mass B=1) (cx : 1/(X.card:ℝ) ≤ 16*(1/partition k T B)) :
    WeightedWindow.cutoff (WeightedWindow.alg (RealShiftLaw.uniform X hx) (mark T B k W)) (1/32) ≤
      2^batches (gap T B k W) := by
  let Φ := WeightedWindow.alg (RealShiftLaw.uniform X hx) (mark T B k W)
  let v := gap T B k W
  have sq : Φ^2 ≤ 32*Real.exp v := by
    dsimp only [Φ,WeightedWindow.alg]
    rw [uniform_forward_eq]
    exact (UniformSignalNorm.algebra_norm_sq X _ hx).trans (mark_ratio T X B k hk hw ht hx hb mb cx)
  have ep := Real.one_le_exp (le_max_left (0:ℝ) v)
  have ex := Real.exp_le_exp.mpr (le_max_right (0:ℝ) v)
  have up : Φ ≤ 6*Real.exp (max 0 v) := by
    nlinarith only [sq,ex,ep,mul_nonneg (sub_nonneg.mpr ep) (Real.exp_pos (max 0 v)).le,
      sq_nonneg (Φ-6*Real.exp (max 0 v))]
  have ma : max 1 Φ ≤ max 1 (6*Real.exp (max 0 v)) := max_le_max_left _ up
  apply le_trans _ (Nat.le_pow_clog (by decide : 1<2) (limitK v))
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log
  · have := le_max_left (1:ℝ) Φ
    change 0<2*(32*max 1 Φ)/(1/32:ℝ)
    positivity
  · change 2*(32*max 1 Φ)/(1/32:ℝ) ≤ 2*(32*max 1 (6*Real.exp (max 0 v)))/(1/32:ℝ)
    linarith

/-- The source entropy cost is exact up to the constant from vector selection. -/
noncomputable def sourceBudget (T D : Finset (ZMod n)) (Z : ℝ) :=
  1+Real.log (16*((T+D).card:ℝ)/Z)

/-- The receiver entropy cost controls its entire displacement neighbourhood. -/
noncomputable def receiverBudget (T N : Finset (ZMod n)) (k : ℕ) (U Z : ℝ) :=
  1+Real.log (256*((T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z))

private theorem log_reach {S X E : Finset (ZMod n)} (hx : X.Nonempty)
    (hs : S.Nonempty) (j : ℕ) (sub : AdditivePath.reach S X j ⊆ E) {A : ℝ}
    (ca : (E.card:ℝ)/X.card ≤ A) :
    0 < 1+Real.log A ∧ Real.log ((AdditivePath.reach S X j).card:ℝ)-
      AdaptiveEntropy.entropy (RealShiftLaw.uniform X hx).val ≤ 1+Real.log A := by
  let R := AdditivePath.reach S X j
  have xr : X ⊆ R := RealShiftLaw.reach_monotone S X hs (Nat.zero_le j)
  have mx : 0 < (X.card:ℝ) := by exact_mod_cast hx.card_pos
  have mr : 0 < (R.card:ℝ) := by exact_mod_cast (hx.mono xr).card_pos
  have xe : X ⊆ E := xr.trans sub
  have ex : (X.card:ℝ) ≤ E.card := by exact_mod_cast card_le_card xe
  have re : (R.card:ℝ) ≤ E.card := by exact_mod_cast card_le_card sub
  have pos : 0 ≤ Real.log A := Real.log_nonneg ((one_le_div mx).2 ex |>.trans ca)
  refine ⟨by linarith,?_⟩
  rw [RealShiftLaw.entropy_uniform, ← Real.log_div mr.ne' mx.ne']
  have cmp := (div_le_div_of_nonneg_right re mx.le).trans ca
  exact (Real.log_le_log (div_pos mr mx) cmp).trans (by linarith)

/-- The two support enlargements of the actual adaptive theorem satisfy
the prices assigned to the original rich vector simultaneously. -/
theorem reach_budgets (C S : Frame n) (T X Y N : Finset (ZMod n)) (k t : ℕ) {Z U : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (xt : X ⊆ T) (hz : 0<Z)
    (cx : 1/(X.card:ℝ) ≤ 16*(1/Z))
    (cy : ((Y+RichAnchor.buffer C).card:ℝ)/Y.card ≤ 256*((T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z))
    (anchor : ∀ (X : Finset (ZMod n)) j, j≤3*t+2 →
      AdditivePath.reach S.window X j ⊆ X+RichAnchor.buffer C) :
    let Q := sourceBudget T (RichAnchor.buffer C) Z
    let P := receiverBudget T N k U Z
    0<Q ∧ 0<P ∧
      Real.log ((AdditivePath.reach S.window X (2*t+1)).card:ℝ)-
        AdaptiveEntropy.entropy (RealShiftLaw.uniform X hX).val ≤ Q ∧
      Real.log ((AdditivePath.reach S.window Y (3*t)).card:ℝ)-
        AdaptiveEntropy.entropy (RealShiftLaw.uniform Y hY).val ≤ P := by
  let D := RichAnchor.buffer C
  have sub : X+D ⊆ T+D := by
    intro z h
    obtain ⟨x,hx,d,hd,rfl⟩ := mem_add.mp h
    exact add_mem_add (xt hx) hd
  have sc : ((T+D).card:ℝ)/X.card ≤ 16*((T+D).card:ℝ)/Z := calc
    _ = ((T+D).card:ℝ)*(1/(X.card:ℝ)) := by ring
    _ ≤ ((T+D).card:ℝ)*(16*(1/Z)) := mul_le_mul_of_nonneg_left cx (Nat.cast_nonneg _)
    _ = _ := by ring
  obtain ⟨p1,c1⟩ := log_reach hX S.window_nonempty _ ((anchor X _ (by omega : 2*t+1≤3*t+2)).trans sub) sc
  obtain ⟨p2,c2⟩ := log_reach hY S.window_nonempty _ (anchor Y (3*t) (by omega)) cy
  exact ⟨p1,p2,c1,c2⟩

end R3.UniformRichLens
