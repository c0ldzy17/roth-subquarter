import R3.PaidSeedGeometry

/-! The doubled sampling frame retains the two physical shell controls.
All three scale allocations are charged to the starting state only. -/

open Finset
namespace R3.SampleGeometryCost
open PhysicalChart (State Frame MinorFrame)
open SeedGeometry (Stack)
open FinePhysicalShell (Fine enlarged)
open OddPhysicalDoubling (transported twice)
open PaidSeedGeometry (DenseSeed stage_minor stage_logWidth)

private theorem transported_section {n : ℕ} [NeZero n] (e : ZMod n ≃+ ZMod n)
    (B : Frame n) (w : Fin B.rank → ℕ) :
    Bohr.window (fun i => (B.freq i).comp e.symm.toAddMonoidHom) w=(Bohr.window B.freq w).image e := by
  ext x
  rw [Bohr.mem_window]
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨e.symm x, Bohr.mem_window.mpr h,e.apply_symm_apply x⟩
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    intro i
    simpa using Bohr.mem_window.mp hy i

theorem transported_fine {n : ℕ} [NeZero n] (e : ZMod n ≃+ ZMod n)
    (B : Frame n) (hf : Fine B) : Fine (transported e B) := by
  have cardEq (w : Fin B.rank → ℕ) :
      (Bohr.window (fun i => (B.freq i).comp e.symm.toAddMonoidHom) w).card=(Bohr.window B.freq w).card := by
    rw [transported_section, Finset.card_image_of_injective _ e.injective]
  have wc : (transported e B).window.card = B.window.card := cardEq B.width
  constructor
  · change ((Bohr.window (fun i => (B.freq i).comp e.symm.toAddMonoidHom)
      (fun i => B.width i+B.width i/FinePhysicalShell.scaleDiv B.rank)).card:ℝ) ≤
      (1+1/100000:ℝ)*(transported e B).window.card
    rw [cardEq,wc]
    exact hf.1
  · change (Bohr.window (fun i => (B.freq i).comp e.symm.toAddMonoidHom)
      (fun i => B.width i+B.width i/(1024*(B.rank+2)))).card ≤ 2*(transported e B).window.card
    rw [cardEq,wc]
    exact hf.2

private theorem minor_chain {n : ℕ} [NeZero n] {B U V : Frame n} {a b : ℕ}
    (p : MinorFrame B U a) (q : MinorFrame U V b) (hr : U.rank=B.rank) :
    MinorFrame B V (a+b) := by
  refine ⟨q.1.trans p.1,?_⟩
  have step := q.2
  rw [hr] at step
  rw [pow_add,← div_div]
  exact (div_le_div_of_nonneg_right p.2 (by positivity)).trans step

theorem sample_minor {N : ℕ} {B : Frame (2*N+1)} (q : Stack B) :
    MinorFrame B q.sample 150 :=
  minor_chain (minor_chain (stage_minor q.wide) (stage_minor q.mid) rfl) (stage_minor q.inner) rfl

theorem sample_fine {N : ℕ} {B : Frame (2*N+1)} (q : Stack B) : Fine q.sample :=
  transported_fine (twice N) q.inner.out q.inner.fine_out

theorem sample_logWidth {N : ℕ} {B : Frame (2*N+1)} (q : Stack B) :
    q.sample.logWidth ≤ B.logWidth+150*Real.log (2+B.rank:ℝ) := by
  have a := stage_logWidth q.wide
  have b := stage_logWidth q.mid
  have c := stage_logWidth q.inner
  change q.mid.out.logWidth ≤ q.wide.out.logWidth+50*Real.log (2+B.rank:ℝ) at b
  change q.sample.logWidth ≤ q.mid.out.logWidth+50*Real.log (2+B.rank:ℝ) at c
  linarith

/-- The physically recentered sparse source used by the moment iteration. -/
theorem seed_live {N : ℕ} {s : State (2*N+1)} (q : DenseSeed s) :
    (CyclicExtremizer.restrictAt s.A q.layout.wide.out.window q.center).Nonempty := by
  apply card_pos.mp
  have pos : 0<TwoWindowCenter.atCenter s.A q.layout.wide.out.window q.center :=
    (mul_pos (by norm_num : (0:ℝ)<1-1/4096) s.density_pos).trans_le q.wideDens
  have w := div_pos_iff_of_pos_right (a := ((CyclicExtremizer.restrictAt s.A q.layout.wide.out.window q.center).card:ℝ))
    (by exact_mod_cast q.layout.wide.out.window_nonempty.card_pos : (0:ℝ)<q.layout.wide.out.window.card)
  exact_mod_cast w.mp pos

noncomputable def seedState {N : ℕ} {s : State (2*N+1)} (q : DenseSeed s) : State (2*N+1) :=
  s.next q.layout.wide.out q.center (seed_live q)

theorem seed_retained {N : ℕ} {s : State (2*N+1)} (q : DenseSeed s) :
    (1-1/4096:ℝ)*s.density ≤ (seedState q).density := q.wideDens

theorem seed_embed {N : ℕ} {s : State (2*N+1)} (q : DenseSeed s) :
    ∀ x ∈ (seedState q).A, x+q.center ∈ s.A := by
  intro x hx
  exact add_comm q.center x ▸ (Finset.mem_filter.mp hx).2

end R3.SampleGeometryCost
