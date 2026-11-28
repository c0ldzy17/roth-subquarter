import R3.PromotedPayment
import R3.ModerateSeedScale

/-! Uniform positive-slack payment for promoted sources and weighted
receivers. The remaining inputs are the physical carrier and support ledger. -/
open Finset
namespace R3.PromotedModerate
open PhysicalChart SparseFirstLevel ModerateTrial RealShiftLaw AdaptiveEntropy AdditivePath
open ModerateSeed (A J η γ multiplier payment)
open SampleGeometryCost (seedState)
variable {N : ℕ} {s : State (2*N+1)}

theorem ratio (E : Entry s) (H : Finset (ZMod (2*N+1))) {κ : ℝ} (k1 : κ≤1)
    (contrast : Real.exp (Real.log (17/16:ℝ)/2)*(H.card:ℝ)≤κ*E.W) :
    (H.card:ℝ)/(A E).card≤2*Real.exp (2+s.profile.deficit) := by
  have wp : 0<E.W := Nat.cast_pos.mpr E.seed.layout.wide.out.window_nonempty.card_pos
  have ap : 0<((A E).card:ℝ) := Nat.cast_pos.mpr (seedState E.seed).live.card_pos
  have h := (mul_le_mul_of_nonneg_right (Real.one_le_exp (show 0≤Real.log (17/16:ℝ)/2 by
    have := Real.log_nonneg (by norm_num : (1:ℝ)≤17/16); linarith)) (Nat.cast_nonneg (α:=ℝ) H.card)).trans contrast
  have hw : (H.card:ℝ)≤E.W := by linarith only [h,mul_le_mul_of_nonneg_right k1 wp.le]
  have c:=ModerateSeed.seed_cap E
  rw [←Real.log_div (by positivity) ap.ne'] at c
  have b:=Real.exp_le_exp.mpr c
  rw [Real.exp_log (div_pos (by positivity) ap)] at b
  nlinarith only [div_le_div_of_nonneg_right hw ap.le,b,Real.exp_pos (2+s.profile.deficit),
    show 2*E.W/(A E).card=2*(E.W/(A E).card) by ring]

theorem uniform_exit (ε M C : ℝ) (hε : 0<ε) (m1 : 1≤M) (c0 : 0≤C) :
    ∃ D : ℝ, 200≤D ∧ ∀ {N : ℕ} {s : State (2*N+1)}, 1≤s.frame.rank →
      ∀ (E : Entry s) (H X Y : Finset (ZMod (2*N+1))) (past q : Law (ZMod (2*N+1)))
        (S : Frame (2*N+1)) {κ e P : ℝ}, H.Nonempty → κ≤1 →
      (1/128:ℝ)*(2+s.profile.deficit)^(-(ε/200))≤κ → e=κ/(2048*(J s:ℝ)) →
      κ≤RealShiftLaw.hit ((uniform (A E) (seedState E.seed).live).smooth past) q (EntropyLevel.marked H) →
      Real.exp (Real.log (17/16:ℝ)/2)*(H.card:ℝ)≤κ*E.W →
      DensePhysical.Protected S → S.rank=s.frame.rank →
      S.logWidth≤s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 →
      Supported q Y → Supported ((uniform (A E) (seedState E.seed).live).smooth past) X →
      (∀ i≤J s, ((reach S.window (reach S.window X i) (2*2^time (A E) H e+1)).card:ℝ)≤2*E.W) →
      Real.log ((reach S.window Y (3*2^time (A E) H e)).card:ℝ)-entropy q.val≤P → 0≤P →
      P≤(M*(2+s.profile.deficit)^(ε/20))*(1+128*(2+s.profile.deficit)^2) →
      ∃ B, FinePhysicalShell.Fine B ∧ GainOn s B D γ ε := by
  let u := ε/200
  have up : 0<u := by dsimp [u]; positivity
  obtain ⟨K,k1,scale⟩ := ModeratePhysicalPrice.seed_scale u up
  let v := 3*u
  let K' := M*K
  have k1' : 1≤K' := one_le_mul_of_one_le_of_one_le m1 k1
  refine ⟨max 200 (payment K' v+C),le_max_left ..,?_⟩
  intro N s d1 E H X Y past q S κ e P hn ktop mass er hit contrast prot rankS previous qs ps shell recv pp pclk
  let L := 2+s.profile.deficit
  have l2 : 2≤L := by dsimp [L]; linarith [s.profile.deficit_nonneg]
  have lp : 0<L := by linarith
  have l1 : 1≤L := by linarith
  have kp : 0<κ := lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos lp _)) mass
  obtain ⟨unit,_,err,_⟩ := scale (A E) H l2 mass er (ratio E H ktop contrast)
  obtain ⟨jp,_,_⟩ := ModerateTrialSelection.length_spec (L:=L) lp.le
  have jr : 0<(J s:ℝ) := by exact_mod_cast jp
  have ep : 0<e := er ▸ div_pos kp (by positivity)
  have e1 : e≤1 := by
    have j1 : 1≤(J s:ℝ) := by exact_mod_cast (show 1≤J s from jp)
    rw [er,div_le_iff₀ (by positivity)]; linarith only [j1,ktop]
  obtain ⟨out,R,fine,rank,rad,floor,fee,height⟩ :=
    transfer E H X Y hn past q S prot rankS qs ps kp ktop pp er hit contrast shell recv
  let g := η*peak (uniform (A E) (seedState E.seed).live) E.W out
  have gl : 0≤Real.log g := (Real.log_nonneg (by norm_num : (1:ℝ)≤1+1/16384)).trans floor
  have s1 : 1≤M*L^(ε/20) :=
    one_le_mul_of_one_le_of_one_le m1 (Real.one_le_rpow l1 (by positivity))
  have units : ModeratePhysicalPrice.unitFee (time (A E) H e) P e≤K'*L^(2+5*v) := by
    have base := scale_fee (time (A E) H e) (by positivity : 0≤1+128*L^2) s1 ep pclk
    refine base.trans ((mul_le_mul_of_nonneg_left unit (by linarith only [s1] : 0≤M*L^(ε/20))).trans_eq ?_)
    change M*L^(ε/20)*(K*L^(2+5*u))=M*K*L^(2+5*v)
    rw [show M*L^(ε/20)*(K*L^(2+5*u))=M*K*(L^(ε/20)*L^(2+5*u)) by ring,←Real.rpow_add lp]
    congr 2
    dsimp [v,u]; ring
  have expCost : 1/e≤K'*L^(v+1) := by
    apply err.trans
    apply mul_le_mul (le_mul_of_one_le_left (by linarith only [k1]) m1)
      (Real.rpow_le_rpow_of_exponent_le l1 (by dsimp [v]; linarith only [up])) (by positivity)
      (by linarith only [k1'])
  have fee' := fee.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left units ModerateSeed.multiplier_pos.le).trans_eq
      (show multiplier*(K'*L^(2+5*v))=(multiplier*K')*L^(2+5*v) by ring)) gl)
  obtain ⟨V,hV,real⟩ := pay E out S R k1' (show 0<v by dsimp [v]; positivity) (ε:=ε)
    (by dsimp [v,u]; linarith only [hε]) ep e1 c0 d1 rankS previous fine rank rad expCost floor fee' height
  exact ⟨V,hV,ModerateSeed.enlarge (le_max_right ..) (Real.log_nonneg (by norm_num : (1:ℝ)≤1+1/16384)) real⟩

end R3.PromotedModerate
