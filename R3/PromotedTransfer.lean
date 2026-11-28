import R3.ModerateExit

/-! A moderate exit after arbitrary preceding rich windows. The measured
parent peak always refers to the original arithmetic set. The receiver may
be any real law with the displayed entropy budget. -/
open Finset
namespace R3.PromotedModerate
open RealShiftLaw PhysicalChart ModerateTrial AdaptiveEntropy AdditivePath SparseFirstLevel
open ModerateSeed (η γ A J)
open SampleGeometryCost (seedState)

variable {N : ℕ} {s : State (2*N+1)}

theorem transfer (E : Entry s) (H X Y : Finset (ZMod (2*N+1))) (hn : H.Nonempty)
    (past q : Law (ZMod (2*N+1))) (S : Frame (2*N+1)) (prot : DensePhysical.Protected S)
    (rankS : S.rank=s.frame.rank) (qs : Supported q Y)
    (xp : Supported ((uniform (A E) (seedState E.seed).live).smooth past) X)
    {κ e P : ℝ} (hp : 0<κ) (h1 : κ≤1) (hP : 0≤P) (er : e=κ/(2048*(J s:ℝ)))
    (hit : κ≤RealShiftLaw.hit ((uniform (A E) (seedState E.seed).live).smooth past) q (EntropyLevel.marked H))
    (contrast : Real.exp (Real.log (17/16:ℝ)/2)*(H.card:ℝ)≤κ*E.W)
    (shell : ∀ i≤J s, ((reach S.window (reach S.window X i) (2*2^time (A E) H e+1)).card:ℝ)≤2*E.W)
    (recv : Real.log ((reach S.window Y (3*2^time (A E) H e)).card:ℝ)-entropy q.val≤P) :
    ∃ (out : Output (2*N+1)) (R : ℕ), FinePhysicalShell.Fine out.frame ∧
      out.frame.rank≤s.frame.rank+R ∧
      out.frame.radius=min (S.radius/(PhaseFrame.divisor S.rank R (WeightedWindow.tolerance e):ℝ))
        (PhaseFrame.newRadius (WeightedWindow.tolerance e) R)/2 ∧
      let G := peak (uniform (A E) (seedState E.seed).live) E.W out
      γ≤Real.log (η*G) ∧ (R:ℝ)≤ModerateSeed.multiplier*ModeratePhysicalPrice.unitFee (time (A E) H e) P e*Real.log (η*G) ∧
      η*G≤(s.frame.window.card:ℝ)*RichExtraction.conv (Bohr.uniform s.A) (Bohr.uniform out.frame.window)
        (out.center+E.seed.center) := by
  have wp : 0<E.W := Nat.cast_pos.mpr E.seed.layout.wide.out.window_nonempty.card_pos
  have hL : 0≤2+s.profile.deficit := by linarith [s.profile.deficit_nonneg]
  obtain ⟨jp,js,_⟩ := ModerateTrialSelection.length_spec hL
  have jr : 0<(J s:ℝ) := by exact_mod_cast jp
  have jr1 : 1≤(J s:ℝ) := by exact_mod_cast (show 1≤J s from jp)
  have ep : 0<e := er ▸ div_pos hp (by positivity)
  have e1 : e≤1 := by rw [er,div_le_iff₀ (by positivity)]; linarith only [h1,jr1]
  have f : Real.exp γ*(H.card:ℝ)≤η*(κ-2*(J s:ℝ)*e)*E.W := by
    have eq : κ-2*(J s:ℝ)*e=(1023/1024:ℝ)*κ := by rw [er]; field_simp [jr.ne']; ring
    rw [eq]
    have sq : (Real.exp (Real.log (17/16:ℝ)/2))^2=17/16 := by
      rw [sq,←Real.exp_add,add_halves,Real.exp_log (by norm_num)]
    have bot : 101/100≤Real.exp (Real.log (17/16:ℝ)/2) := by
      nlinarith only [sq,Real.exp_pos (Real.log (17/16:ℝ)/2)]
    have c := (mul_le_mul_of_nonneg_right bot (Nat.cast_nonneg (α:=ℝ) H.card)).trans contrast
    unfold γ η; rw [Real.exp_log (by norm_num)]
    nlinarith only [c,Nat.cast_nonneg (α:=ℝ) H.card]
  obtain ⟨o,R,fine,rank,_,rad,floor,fee⟩ := select_after S prot (A E) H Y (seedState E.seed).live hn
    X past q xp qs (J s) wp ep e1 hP (by norm_num [η] : 0<η) (by norm_num [η])
    (Real.log_pos (by norm_num : (1:ℝ)<1+1/16384))
    (by linarith [s.profile.deficit_nonneg] : 1≤2+s.profile.deficit)
    (by unfold J; linarith only [js] : 2+s.profile.deficit<(2:ℝ)^J s) (ModerateSeed.seed_cap E)
    hit f shell recv
  refine ⟨o,R,fine,rankS ▸ rank,rad,floor,fee,?_⟩
  have h := RichPhysical.parent_peak s (seedState E.seed) o.frame o.center E.seed.center
    (SampleGeometryCost.seed_retained E.seed) (SampleGeometryCost.seed_embed E.seed)
  simp only [RichPhysical.uniform_mask] at h
  unfold peak
  rw [smooth_val,RichExtraction.conv_comm]
  exact h

theorem scale_fee (b : ℕ) {P P₀ e M : ℝ} (_p0 : 0≤P₀) (m1 : 1≤M) (he : 0<e) (hp : P≤M*P₀) :
    ModeratePhysicalPrice.unitFee b P e ≤ M*ModeratePhysicalPrice.unitFee b P₀ e := by
  have d := div_le_div_of_nonneg_right hp (sq_nonneg e)
  have z := mul_le_mul_of_nonneg_left d (by positivity : 0≤144*((b:ℝ)+1))
  have c := mul_le_mul_of_nonneg_right m1 (by positivity : 0≤32*((b:ℝ)+1)+16*Real.log 4+1)
  unfold ModeratePhysicalPrice.unitFee
  have e0 : e^2≠0 := (sq_pos_of_pos he).ne'
  field_simp [e0] at z ⊢
  have addc := mul_le_mul_of_nonneg_right c (sq_nonneg e)
  nlinarith only [z,addc]

end R3.PromotedModerate
