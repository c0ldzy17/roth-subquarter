import R3.PromotedExit
import R3.PromotedAnchorPrice
import R3.PromotedEnvelope
import R3.PhysicalColdRepeat

/-! The moderate alternative on a persistent physical node. Only its
previously accumulated carrier budget and geometric containment are carried. -/
open Finset
open scoped Pointwise
namespace R3.PromotedModerate
open PhysicalChart ColdPhysicalState SparseFirstLevel ModerateTrial RealShiftLaw
open ModerateSeed (A J η γ)
open SampleGeometryCost (seedState)

theorem node_exit (ε M C : ℝ) (hε : 0<ε) (m1 : 1≤M) (c0 : 0≤C) :
    ∃ D : ℝ, 200≤D ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank →
      ∀ (E : Entry s) (past : Law (ZMod (2*N+1))) (node : Node (2*N+1)),
      Supported past (reserve E.seed.layout) → node.C.window⊆reserve E.seed.layout →
      node.C.rank=s.frame.rank →
      node.C.logWidth≤s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 →
      1+node.P≤(M*(2+s.profile.deficit)^(ε/20))*(1+128*(2+s.profile.deficit)^2) →
      ∀ H : Finset (ZMod (2*N+1)), H.Nonempty →
        let ν:=(uniform (A E) (seedState E.seed).live).smooth past
        let law:=node.law ν
        (∀ x∈H, Real.exp (Real.log (17/16:ℝ)/2)≤E.W*law.val x) →
        (1/128:ℝ)*(2+s.profile.deficit)^(-(ε/200))≤∑ x∈H,law.val x →
        ∃ V, FinePhysicalShell.Fine V ∧ GainOn s V D γ ε := by
  let v := ε/200
  have vp : 0<v := by dsimp [v]; positivity
  obtain ⟨K,k1,scale⟩:=ModeratePhysicalPrice.seed_scale v vp
  let K' := K+12
  have k1' : 1≤K' := by dsimp [K']; linarith only [k1]
  have wp0 : 0≤widthPrice K' 0 0 := by
    have cr := Real.log_nonneg (show 1≤constRadius by unfold constRadius; nlinarith [Real.pi_pos])
    have a := Real.log_nonneg k1'
    have b := Real.log_nonneg (by norm_num : (1:ℝ)≤24000000000000)
    unfold widthPrice
    linarith only [cr,a,b]
  obtain ⟨D,hD,go⟩:=uniform_exit ε M (C+widthPrice K' 0 0) hε m1 (add_nonneg c0 wp0)
  refine ⟨D,hD,?_⟩
  intro N s d1 E past node hs sub rk prev price H hH
  dsimp only
  intro lo mass
  let L:=2+s.profile.deficit
  let ν:=(uniform (A E) (seedState E.seed).live).smooth past
  let law:=node.law ν
  let κ:=∑ x∈H,law.val x
  let e:=κ/(2048*(J s:ℝ))
  let t:=2^time (A E) H e
  have l2 : 2≤L := by dsimp [L]; linarith only [s.profile.deficit_nonneg]
  have lp : 0<L := by linarith only [l2]
  have ktop : κ≤1 := by
    dsimp [κ]
    rw [←law.total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => law.nonneg z)
  have ct : Real.exp (Real.log (17/16:ℝ)/2)*(H.card:ℝ)≤κ*E.W := by
    have b := Finset.sum_le_sum (s:=H) (fun x hx=>lo x hx)
    simpa only [sum_const,nsmul_eq_mul,←mul_sum,mul_comm] using b
  obtain ⟨_,_,_,clock⟩:=scale (A E) H l2 mass (show e=κ/(2048*(J s:ℝ)) from rfl) (ratio E H ktop ct)
  have mcap : 1+((J s+t:ℕ):ℝ)≤K'*L := by
    push_cast
    have j : (J s:ℝ)≤9*L := trial_count l2
    change (t:ℝ)≤K*L at clock
    dsimp [K']
    nlinarith only [j,clock,l2]
  obtain ⟨S,prot,rank,rad,shell,rec⟩:=envelope E node sub (A E) (seedState E.seed).contained (J s) t
  have width := anchor_width node.C S (J s+t) k1' l2 (rk ▸ d1) mcap rank rad
  rw [rk] at width
  have pre : S.logWidth≤s.frame.logWidth+(C+widthPrice K' 0 0)*Real.log (2+s.profile.rank*L)^2 := by
    change node.C.logWidth≤s.frame.logWidth+C*Real.log (2+(s.frame.rank:ℝ)*L)^2 at prev
    change _≤s.frame.logWidth+(C+widthPrice K' 0 0)*Real.log (2+(s.frame.rank:ℝ)*L)^2
    nlinarith only [width,prev]
  let T:=reserve E.seed.layout
  have su : Supported ν (A E+T) := smooth_supported _ _ _ _ (uniform_supported (A E) _) hs
  have eq : law.val=(ν.smooth node.aux).val := RichExtraction.conv_comm _ _
  have test : κ≤RealShiftLaw.hit ν node.aux (EntropyLevel.marked H) := by
    rw [AdaptiveWindowTransfer.hit_mass]
    dsimp [κ]; rw [eq]
  exact go d1 E H (A E+T) (RichAnchor.translate node.o node.C.window) past node.aux S hH ktop
    mass (show e=κ/(2048*(J s:ℝ)) from rfl) test ct prot (rank.trans rk) pre
    (fun z hz=>node.support z (lt_of_le_of_ne (node.aux.nonneg z) (Ne.symm hz))) su shell rec
    (by linarith only [node.pos]) price

end R3.PromotedModerate
