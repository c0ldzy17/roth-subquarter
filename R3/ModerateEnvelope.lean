import R3.ModerateTrial
import R3.RichAnchor
import R3.SampleGeometryCost

/-! A single physical anchor contains all posterior steps of all moderate
trials. Source and receiver support pay a fixed factor two in volume. -/
open Finset
open scoped Pointwise
namespace R3.ModerateTrial
open RichAnchor FinePhysicalShell RealShiftLaw PhysicalChart AdditivePath
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem reach_compose (S X : Finset (ZMod n)) (i j : ℕ) :
    reach S (reach S X i) j = reach S X (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact congrArg (· +(S-S)) ih

theorem next_support (p : Law (ZMod n)) (V S : Frame n) (X : Finset (ZMod n)) (i : ℕ)
    (hp : Supported p (reach S.window X i)) (sub : V.window⊆S.window) :
    Supported (p.smooth (uniform V.window V.window_nonempty)) (reach S.window X (i+1)) := by
  apply smooth_supported p _ _ _ hp
  intro z nz
  have hz := sub ((uniform_supported V.window V.window_nonempty) z nz)
  simpa using sub_mem_sub hz (show (0:ZMod n)∈S.window from Bohr.zero_mem S.freq S.width)

theorem buffer_sub (C : Frame n) : buffer C ⊆ C.window :=
  Bohr.mono _ (fun _ => Nat.div_le_self _ _)

theorem source_box {N : ℕ} {B : Frame (2*N+1)} (q : SeedGeometry.Stack B)
    (A : Finset (ZMod (2*N+1))) (ha : A⊆q.wide.out.window) :
    A+buffer q.sample ⊆ enlarged q.wide.out := by
  intro z hz
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_add.mp hz
  have vv := buffer_sub _ hv
  simpa using q.sample_cover (ha hx) vv (Bohr.zero_mem q.sample.freq q.sample.width)

theorem receiver_box (C : Frame n) (I : Finset (ZMod n)) (hi : I⊆C.window) :
    I+buffer C ⊆ enlarged C := by
  intro z hz
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_add.mp hz
  exact Bohr.add_mem (hi hx) hv

/-- The chosen anchor suffices simultaneously for all J trials and each
temporary posterior walk through time 2^b. Its width is explicit. -/
theorem common_anchor {N : ℕ} {B : Frame (2*N+1)} (q : SeedGeometry.Stack B)
    (A I : Finset (ZMod (2*N+1))) (ha : A⊆q.wide.out.window) (hi : I⊆q.sample.window)
    (J t : ℕ) :
    ∃ S : Frame (2*N+1), DensePhysical.Protected S ∧ S.rank=q.sample.rank ∧ S.window⊆q.sample.window ∧
      S.radius=q.sample.radius/(narrowCost q.sample.rank (RichAnchor.scale q.sample (J+t)):ℝ) ∧
      (∀ i≤J, ((reach S.window (reach S.window A i) (2*t+1)).card:ℝ)≤2*q.wide.out.window.card) ∧
      ((reach S.window I (3*t)).card:ℝ) ≤2*q.sample.window.card := by
  obtain ⟨S,hs,rank,sub,rad,cover⟩ := RichAnchor.anchor q.sample (J+t)
  refine ⟨S,hs,rank,sub,rad,?_,?_⟩
  · intro i ilo
    rw [reach_compose]
    have incl := (cover A (i+(2*t+1)) (by omega)).trans (source_box q A ha)
    have c : ((reach S.window A (i+(2*t+1))).card:ℝ) ≤ (enlarged q.wide.out).card := by
      exact_mod_cast card_le_card incl
    have hn : (0:ℝ) ≤ q.wide.out.window.card := by positivity
    nlinarith only [c,q.wide_volume,hn]
  · have incl := (cover I (3*t) (by omega)).trans (receiver_box q.sample I hi)
    have c : ((reach S.window I (3*t)).card:ℝ) ≤ (enlarged q.sample).card := by
      exact_mod_cast card_le_card incl
    have sz := (SampleGeometryCost.sample_fine q).1
    have hn : (0:ℝ) ≤ q.sample.window.card := by positivity
    nlinarith only [c,sz,hn]

end R3.ModerateTrial
