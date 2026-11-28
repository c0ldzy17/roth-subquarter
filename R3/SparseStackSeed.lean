import R3.PhysicalWindowSeed
import R3.SeedGeometry

/-! Discharge the fixed-window seed hypotheses on the three nested Bohr
frames from the physical geometry construction. -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.CyclicExtremizer R3.TwoWindowCenter R3.FinePhysicalShell
open R3.SeedGeometry R3.RichExtraction R3.FirstCompanionExtract

namespace R3.SparseStackSeed
variable {N : ℕ}
abbrev Z := ZMod (2*N+1)

theorem law_eq_normalize_mask {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : law A = normalize (mask A) := by
  funext z
  rw [RichExtraction.normalize,mass_mask]
  by_cases hz : z∈A <;> simp [law,MidpointSeed.ind,mask,hz]

theorem companion_at_center {s : State (2*N+1)} (q : Stack s.frame) (x : ZMod (2*N+1))
    (dw : (1-1/4096:ℝ)*s.density≤atCenter s.A q.wide.out.window x)
    (dm : (1-1/4096:ℝ)*s.density≤atCenter s.A q.mid.out.window x)
    (large : 2*((enlarged q.wide.out).card:ℝ)≤((restrictAt s.A q.wide.out.window x).card:ℝ)^2) :
    ∃ I : Finset (ZMod (2*N+1)), I.Nonempty ∧ I⊆q.sample.window ∧
      Real.log ((q.sample.window.card:ℝ)/I.card) ≤ 128*(2+s.profile.deficit)^2 ∧
      17/16 ≤ (q.wide.out.window.card:ℝ)*∑ z,
        (conv (normalize (mask (restrictAt s.A q.wide.out.window x))) (normalize (mask I)) z)^2 := by
  let A := restrictAt s.A q.wide.out.window x
  let T := restrictAt s.A q.mid.out.window x
  let E := enlarged q.wide.out
  let P := q.outerBox
  let C := q.sample.window
  let W := (q.wide.out.window.card:ℝ)
  let V := (q.mid.out.window.card:ℝ)
  let α := s.density
  have wa : 0<W := Nat.cast_pos.mpr q.wide.out.window_nonempty.card_pos
  have va : 0<V := Nat.cast_pos.mpr q.mid.out.window_nonempty.card_pos
  have ha : 0<α := s.density_pos
  have hretain : 0<(1-1/4096:ℝ)*α := mul_pos (by norm_num) ha
  change (1-1/4096:ℝ)*α≤(A.card:ℝ)/W at dw
  change (1-1/4096:ℝ)*α≤(T.card:ℝ)/V at dm
  have bw := (le_div_iff₀ wa).mp dw
  have bt := (le_div_iff₀ va).mp dm
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hretain wa).trans_le bw))
  have hT : T.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hretain va).trans_le bt))
  have Awide : A⊆q.wide.out.window := filter_subset ..
  have Tmid : T⊆q.mid.out.window := filter_subset ..
  have TA : T⊆A := by
    intro a ha'
    obtain ⟨vm,aa⟩ := mem_filter.mp ha'
    exact mem_filter.mpr ⟨q.mid.subset vm,aa⟩
  have hC : C.Nonempty := q.sample.window_nonempty
  have hE : E.Nonempty := by
    obtain ⟨a,am⟩ := hA
    exact ⟨a,q.core_contains (Awide am)⟩
  have hP : P.Nonempty := by
    obtain ⟨a,am⟩ := hT
    obtain ⟨u,um⟩ := hC
    exact ⟨_,q.outer_cover (Tmid am) um um⟩
  have wide : (E.card:ℝ)≤(65/64:ℝ)*W := by
    have h := q.wide_volume
    change (E.card:ℝ)≤(1+1/100000:ℝ)*W at h
    linarith
  have source : α/2*W≤A.card := by nlinarith [mul_pos ha wa]
  have mid : (P.card:ℝ)≤(2/α)*(T.card:ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).mpr
    have h := q.outer_volume
    change (P.card:ℝ)≤(1+1/100000:ℝ)*V at h
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le,bt,mul_pos ha va]
  have cover (a : _) (at' : a∈T) (z : _) (az : z∈A) := q.midpoint_cover (Tmid at') (Awide az)
  have fit (a : _) (at' : a∈T) (u : _) (hu : u∈C) (v : _) (hv : v∈C) := q.outer_cover (Tmid at') hu hv
  have shifts (u : _) (hu : u∈C) (v : _) (hv : v∈C) (z : _) (hz : z∈A) :
      z-(u-v)∈E ∧ z+(u-v)∈E := by
    exact ⟨by rw [show z-(u-v)=z+(v-u) by abel]; exact q.sample_cover (Awide hz) hv hu,
      q.sample_cover (Awide hz) hu hv⟩
  obtain ⟨I,live,inside,cost,energy⟩ := PhysicalWindowSeed.companion A E T C P W α
    hA hE hT hC hP ha s.density_le_one wa (free_restrictAt s.free _ _) TA
    large wide source mid cover fit shifts
  refine ⟨I,live,inside,?_,?_⟩
  · simpa only [C,α,one_div,State.profile] using cost
  · simpa only [W,A,law_eq_normalize_mask] using energy

end R3.SparseStackSeed
