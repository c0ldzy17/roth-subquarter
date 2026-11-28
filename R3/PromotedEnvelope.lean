import R3.ColdPhysicalState
import R3.ModerateRun
import R3.SparseFirstLevel
import R3.SampleGeometryCost

/-! Simultaneous source and receiver envelopes on an arbitrary persistent
cold carrier. The preceding rich windows enter through their total shift. -/
open Finset
open scoped Pointwise
namespace R3.PromotedModerate
open PhysicalChart ColdPhysicalState RealShiftLaw AdaptiveEntropy AdditivePath
open FinePhysicalShell (Fine enlarged)
variable {N : ℕ} {s : State (2*N+1)}

noncomputable def reserve {B : Frame (2*N+1)} (q : SeedGeometry.Stack B) :=
  Bohr.window B.freq (fun i=>4*q.inner.w i)

theorem sample_reserved {B : Frame (2*N+1)} (q : SeedGeometry.Stack B) : q.sample.window⊆reserve q := by
  intro x hx
  exact Bohr.mono B.freq (fun i => by change q.inner.w i+q.inner.w i≤4*q.inner.w i; omega) (q.sample_width hx)

theorem two_shifts {B : Frame (2*N+1)} (q : SeedGeometry.Stack B)
    {A : Finset (ZMod (2*N+1))} (ha : A⊆q.wide.out.window) :
    (A+reserve q)+reserve q ⊆ enlarged q.wide.out := by
  intro x hx
  obtain ⟨y,hy,b,hb,rfl⟩ := mem_add.mp hx
  obtain ⟨a,aa,t,tt,rfl⟩ := mem_add.mp hy
  have aa' : a∈Bohr.window B.freq q.wide.w := ha aa
  apply Bohr.mono B.freq _ (Bohr.add_mem (χ:=B.freq) (r:=fun i=>4*q.inner.w i)
    (Bohr.add_mem (χ:=B.freq) (r:=fun i=>4*q.inner.w i) aa' tt) hb)
  intro i
  have mid : 8*q.mid.w i ≤ q.wide.w i/FinePhysicalShell.scaleDiv B.rank := q.mid.reserve i
  have iid : q.inner.w i≤q.mid.w i := q.inner.subwidth i
  change q.wide.w i+4*q.inner.w i+4*q.inner.w i ≤ q.wide.w i+q.wide.w i/FinePhysicalShell.scaleDiv B.rank
  omega

theorem envelope (E : SparseFirstLevel.Entry s) (node : Node (2*N+1))
    (sub : node.C.window⊆reserve E.seed.layout) (A : Finset (ZMod (2*N+1)))
    (inside : A⊆E.seed.layout.wide.out.window) (J t : ℕ) :
    let T := reserve E.seed.layout
    let Y := RichAnchor.translate node.o node.C.window
    ∃ S : Frame (2*N+1), DensePhysical.Protected S ∧ S.rank=node.C.rank ∧
      S.radius=node.C.radius/(FinePhysicalShell.narrowCost S.rank (RichAnchor.scale node.C (J+t)):ℝ) ∧
      (∀ i≤J, ((reach S.window (reach S.window (A+T) i) (2*t+1)).card:ℝ)≤2*E.W) ∧
      Real.log ((reach S.window Y (3*t)).card:ℝ)-entropy node.aux.val≤1+node.P := by
  dsimp only
  let T := reserve E.seed.layout
  let Y := RichAnchor.translate node.o node.C.window
  obtain ⟨S,prot,rk,_,rad,cover⟩ := RichAnchor.anchor node.C (J+t)
  refine ⟨S,prot,rk,by rw [rk]; exact rad,?_,?_⟩
  · intro i hi
    rw [ModerateTrial.reach_compose]
    have hx := cover (A+T) (i+(2*t+1)) (by omega)
    have inc : (A+T)+RichAnchor.buffer node.C ⊆ (A+T)+T :=
      Finset.add_subset_add (Subset.rfl) ((ModerateTrial.buffer_sub _).trans sub)
    have reachbox := (hx.trans inc).trans (two_shifts E.seed.layout inside)
    have c : ((reach S.window (A+T) (i+(2*t+1))).card:ℝ)≤(enlarged E.seed.layout.wide.out).card := by
      exact_mod_cast card_le_card reachbox
    change _≤2*(E.seed.layout.wide.out.window.card:ℝ)
    nlinarith only [c,E.seed.layout.wide_volume,Nat.cast_nonneg (α:=ℝ) E.seed.layout.wide.out.window.card]
  · have hY : Supported node.aux Y := fun x hx=>node.support x (lt_of_le_of_ne (node.aux.nonneg _) (Ne.symm hx))
    have cap := node.fine
    have incl : Y+RichAnchor.buffer node.C ⊆ RichAnchor.translate node.o (enlarged node.C) := by
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      exact RichAnchor.physical_cover node.C node.o ha hb
    have sup := (cover Y (3*t) (by omega)).trans incl
    have c := RichAnchor.translated_volume node.C node.o cap
    let W : ℝ := node.C.window.card
    have wp : 0<W := Nat.cast_pos.mpr node.C.window_nonempty.card_pos
    have vol : ((reach S.window Y (3*t)).card:ℝ)≤2*W := by
      have w := show ((reach S.window Y (3*t)).card:ℝ)≤(RichAnchor.translate node.o (enlarged node.C)).card by
        exact_mod_cast card_le_card sup
      change _≤(1+1/100000:ℝ)*W at c
      linarith
    have ne := (support_nonempty node.aux hY).mono
      (reach_monotone S.window Y S.window_nonempty (Nat.zero_le (3*t)))
    have en := RichExtraction.entropy_lower_of_cap node.aux.val node.aux.nonneg node.aux.total
      (div_pos (Real.exp_pos node.P) wp) node.cap
    have lc := Real.log_le_log (Nat.cast_pos.mpr ne.card_pos) vol
    rw [Real.log_div (Real.exp_pos _).ne' wp.ne',Real.log_exp] at en
    rw [Real.log_mul (by norm_num) wp.ne'] at lc
    linarith only [en,lc,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end R3.PromotedModerate
