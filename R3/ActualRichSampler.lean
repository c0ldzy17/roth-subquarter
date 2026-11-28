import R3.RichSamplerBudgets
import R3.TranslatedRichTrial
import R3.FinePosteriorTransfer
import R3.WindowPrice

/-! The rich bin's convolution sampler, including its physical frame, is
constructed here from the bin itself. The entropy, Fourier horizon, rank
and radius are calculated before the selected lens vector is known. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichOrders
open PhysicalChart (Frame)
variable {n : ℕ} [NeZero n]

noncomputable def physicalFee (C : Frame n) (T N : Finset (ZMod n)) (B : ZMod n → ℝ)
    (k : ℕ) (W U : ℝ) : ℕ :=
  AdaptiveWindowTransfer.fee (batches (gap T B k W))
    (receiverBudget T N k U (partition k T B))
    (sourceBudget T (RichAnchor.buffer C) (partition k T B)) (1/32)

noncomputable def radiusFactor (C : Frame n) (b R : ℕ) : ℝ :=
  (FinePhysicalShell.narrowCost C.rank (RichAnchor.scale C (2^b)):ℝ) *
    WeightedWindow.widthFactor C.rank R (1/32)

/-- All prices refer to the returned kernel. -/
def frameBill (C : Frame n) (b R : ℕ) (V : Frame n) : Prop :=
  FinePhysicalShell.Fine V ∧ V.rank ≤ C.rank+R ∧ V.window ⊆ C.window ∧
    C.radius/V.radius ≤ radiusFactor C b R

/-- Genuine local sampler with no rank, support growth or entropy
certificate assumed of its selected posterior. -/
theorem paid_rich_sampler (C : Frame n) (T N : Finset (ZMod n)) (B : ZMod n → ℝ)
    (k : ℕ) {W U : ℝ} (hk : 1≤k) (hw : 0<W) (ht : T.Nonempty)
    (hb : ∀ z,0≤B z) (mb : mass B=1) :
    translatedFrames T N (RichAnchor.buffer C) (mark T B k W) B k (partition k T B) U
      (frameBill C (batches (gap T B k W)) (physicalFee C T N B k W U)) := by
  let b := batches (gap T B k W)
  let t := 2^b
  let F := mark T B k W
  let Z := partition k T B
  let P := receiverBudget T N k U Z
  let Q := sourceBudget T (RichAnchor.buffer C) Z
  let R := physicalFee C T N B k W U
  obtain ⟨S,protect,rank,inside,rad,covered⟩ := RichAnchor.anchor C t
  intro X Y hx hy xt _ cx cy test
  obtain ⟨qpos,ppos,qs,ps⟩ := reach_budgets C S T X Y N k t hx hy xt
    (partition_pos k T B ht hb mb) cx cy covered
  let u := RealShiftLaw.uniform X hx
  let q := RealShiftLaw.uniform Y hy
  have ck := dyadic_cutoff T X B k hk hw ht hx hb mb cx
  obtain ⟨V,protectV,vr,vin,vw,a,hold⟩ := AdaptiveWindowTransfer.fine_transfer S protect u q
    X Y F (RealShiftLaw.uniform_supported X hx) (RealShiftLaw.uniform_supported Y hy)
    (by norm_num : 0<(1/32:ℝ)) (by norm_num) ppos.le qpos b ck qs ps
  have tested : 3/16 ≤ ∑ y ∈ F, (u.smooth q).val y := by
    rw [RealShiftLaw.smooth_val]
    change 3/16 ≤ ∑ y ∈ F, conv (Bohr.uniform Y) (Bohr.uniform X) y
    rw [conv_comm]
    exact test
  have rv : S.radius/V.radius ≤ WeightedWindow.widthFactor S.rank R (1/32) :=
    WeightedWindow.radius_price S V R (by norm_num) (by norm_num) vw
  let c : ℝ := FinePhysicalShell.narrowCost C.rank (RichAnchor.scale C t)
  have cp : 0<c := by
    dsimp [c,FinePhysicalShell.narrowCost,FinePhysicalShell.bandSteps]
    exact_mod_cast (show 0<4*(500000*(C.rank+1))*RichAnchor.scale C t from
      Nat.mul_pos (by positivity) (RichAnchor.scale_pos C t))
  have rc : C.radius = c*S.radius := by
    change S.radius=C.radius/c at rad
    rw [rad]; field_simp [cp.ne']
  have paid : C.radius/V.radius ≤ radiusFactor C b R := calc
    _ = c*(S.radius/V.radius) := by rw [rc]; ring
    _ ≤ c*WeightedWindow.widthFactor S.rank R (1/32) := mul_le_mul_of_nonneg_left rv cp.le
    _ = _ := by rw [rank]; rfl
  change V.rank ≤ S.rank+R at vr
  rw [rank] at vr
  exact ⟨V,⟨protectV,vr,vin.trans inside,paid⟩,a,by linarith only [tested,hold]⟩

/-- Usable fixed-hit sampler for any target predicate paid by the explicit,
single-bin rank and radius above. -/
theorem trial_from_bin (C : Frame n) (T N : Finset (ZMod n)) (B : ZMod n → ℝ)
    (k : ℕ) {W U : ℝ} (hk : 1≤k) (hw : 0<W) (ht : T.Nonempty)
    (hb : ∀ z,0≤B z) (mb : mass B=1) (window : (ZMod n→ℝ) → Prop)
    (pays : ∀ V, frameBill C (batches (gap T B k W)) (physicalFee C T N B k W U) V →
      window (normalize (mask V.window))) :
    Trial T N (RichAnchor.buffer C) (mark T B k W) B k (partition k T B) U window :=
  trial_of_translated _ _ _ _ _ _ _ _ window _ pays (paid_rich_sampler C T N B k hk hw ht hb mb)

end R3.UniformRichLens
