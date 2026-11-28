import R3.ModerateRun
import R3.SparseFirstLevel

/-! The initial moderate event from the sparse physical seed produces an
affordable fine frame and a measured gain of the original parent set. -/
open Finset
namespace R3.ModerateSeed
open PhysicalChart SparseFirstLevel SampleGeometryCost ModerateTrial AdaptiveEntropy RealShiftLaw
open RichExtraction (conv)
variable {N : ℕ} {s : State (2*N+1)}

noncomputable def A (E : Entry s) := (seedState E.seed).A
noncomputable def J (s : State (2*N+1)) := ModerateTrialSelection.length (2+s.profile.deficit)
noncomputable def κ (E : Entry s) (H : Finset (ZMod (2*N+1))) :=
  RichExtraction.hit H (conv E.source E.aux)
noncomputable def e (E : Entry s) (H : Finset (ZMod (2*N+1))) := κ E H/(2048*(J s:ℝ))
noncomputable def P (s : State (2*N+1)) := 1+128*(2+s.profile.deficit)^2
noncomputable def η : ℝ := 1-1/4096
noncomputable def γ : ℝ := Real.log (1+1/16384:ℝ)
noncomputable def b (E : Entry s) (H : Finset (ZMod (2*N+1))) := time (A E) H (e E H)
noncomputable def coefficient (E : Entry s) (H : Finset (ZMod (2*N+1))) :=
  2*(1+(1+Real.log (2/η))/γ)*ModeratePhysicalPrice.unitFee (b E H) (P s) (e E H)

theorem seed_hit (E : Entry s) (H : Finset (ZMod (2*N+1))) :
    RealShiftLaw.hit (uniform (A E) (seedState E.seed).live) (uniform E.I E.live) (EntropyLevel.marked H)=κ E H := by
  rw [AdaptiveWindowTransfer.hit_mass]
  unfold κ Entry.source Entry.aux
  simp only [RichPhysical.uniform_mask,smooth_val,uniform,RichExtraction.hit]
  rw [RichExtraction.conv_comm]
  rfl

theorem hit_bounds (E : Entry s) (H : Finset (ZMod (2*N+1))) :
    0≤κ E H ∧ κ E H≤1 := by
  rw [←seed_hit,WeightedWindow.hit_forward]
  let p := uniform (A E) (seedState E.seed).live
  let q := uniform E.I E.live
  refine ⟨(LawFourier.forward_const q 0 0).symm.le.trans
    (LawFourier.forward_mono q (fun z => (WeightedWindow.forward_mark_bounds p H z).1) 0),?_⟩
  exact (LawFourier.forward_mono q (fun z => (WeightedWindow.forward_mark_bounds p H z).2) 0).trans_eq
    (LawFourier.forward_const q 1 0)

theorem seed_contrast (E : Entry s) (H : Finset (ZMod (2*N+1)))
    (lo : ∀ x∈H, Real.exp (Real.log (17/16:ℝ)/2)≤E.response x) :
    Real.exp (Real.log (17/16:ℝ)/2)*(H.card:ℝ)≤κ E H*E.W := by
  have h := Finset.sum_le_sum (s:=H) (fun x hx => lo x hx)
  simpa only [sum_const,nsmul_eq_mul,Entry.response,←mul_sum,κ,RichExtraction.hit,mul_comm] using h

theorem seed_cap (E : Entry s) :
    Real.log (2*E.W)-Real.log (A E).card ≤ 2+s.profile.deficit := by
  have wp : 0<E.W := Nat.cast_pos.mpr E.seed.layout.wide.out.window_nonempty.card_pos
  have ap : 0<((A E).card:ℝ) := by exact_mod_cast (seedState E.seed).live.card_pos
  have r := E.seed.wideDens
  change (1-1/4096:ℝ)*s.density≤((A E).card:ℝ)/E.W at r
  have m := (le_div_iff₀ wp).mp r
  have h : 2*E.W/(A E).card≤4/s.density := by
    rw [div_le_div_iff₀ ap s.density_pos]
    nlinarith only [m,mul_pos wp s.density_pos]
  have c := Real.log_le_log (div_pos (by positivity) ap) h
  rw [Real.log_div (by positivity) ap.ne',Real.log_div (by norm_num) s.density_pos.ne'] at c
  change _ ≤ 2+Real.log s.density⁻¹
  rw [Real.log_inv]
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have l4 : Real.log 4≤2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num at *; linarith
  linarith

/-- The actual budget, hit error, iteration count and geometric radius.
Every quantified output is one of the frames constructed by the sampler. -/
theorem select (E : Entry s) (H : Finset (ZMod (2*N+1))) (hH : H.Nonempty)
    (hp : 0<κ E H) (lo : ∀x∈H, Real.exp (Real.log (17/16:ℝ)/2)≤E.response x) :
    ∃ (S : Frame (2*N+1)) (out : Output (2*N+1)) (R : ℕ),
      S.rank=s.frame.rank ∧
      S.radius=E.seed.layout.sample.radius/(FinePhysicalShell.narrowCost S.rank
        (RichAnchor.scale E.seed.layout.sample (J s+2^b E H)):ℝ) ∧
      FinePhysicalShell.Fine out.frame ∧ out.frame.rank≤s.frame.rank+R ∧
      out.frame.window⊆S.window ∧
      out.frame.radius=min (S.radius/(PhaseFrame.divisor S.rank R (WeightedWindow.tolerance (e E H)):ℝ))
        (PhaseFrame.newRadius (WeightedWindow.tolerance (e E H)) R)/2 ∧
      let G := peak (uniform (A E) (seedState E.seed).live) E.W out
      γ≤Real.log (η*G) ∧ (R:ℝ) ≤ coefficient E H*Real.log (η*G) ∧
      η*G≤(s.frame.window.card:ℝ)*conv (Bohr.uniform s.A) (Bohr.uniform out.frame.window)
        (out.center+E.seed.center) := by
  let T := E.seed.layout
  have wp : 0<E.W := Nat.cast_pos.mpr T.wide.out.window_nonempty.card_pos
  have hL : 0≤2+s.profile.deficit := by linarith [s.profile.deficit_nonneg]
  obtain ⟨jp,js,_⟩ := ModerateTrialSelection.length_spec hL
  have jr : 0<(J s:ℝ) := by exact_mod_cast jp
  have jr1 : 1≤(J s:ℝ) := by exact_mod_cast (show 1≤J s by exact jp)
  have ep : 0<e E H := div_pos hp (by positivity)
  have e1 : e E H≤1 := (div_le_iff₀ (by positivity)).2 (by nlinarith only [(hit_bounds E H).2,jr1])
  have ηp : 0<η := by norm_num [η]
  have η1 : η≤1 := by norm_num [η]
  have γp : 0<γ := Real.log_pos (by norm_num)
  have f : Real.exp γ*(H.card:ℝ)≤η*(κ E H-2*(J s:ℝ)* e E H)*E.W := by
    have eq : κ E H-2*(J s:ℝ)* e E H=(1023/1024:ℝ)*κ E H := by
      unfold e; field_simp [jr.ne']; ring
    rw [eq]
    have sq : (Real.exp (Real.log (17/16:ℝ)/2))^2=17/16 := by
      rw [sq,←Real.exp_add,show Real.log (17/16:ℝ)/2+Real.log (17/16:ℝ)/2=_ from add_halves _,
        Real.exp_log (by norm_num)]
    have bot : 101/100≤Real.exp (Real.log (17/16:ℝ)/2) := by
      nlinarith only [sq,Real.exp_pos (Real.log (17/16:ℝ)/2)]
    have c := (mul_le_mul_of_nonneg_right bot (Nat.cast_nonneg (α:=ℝ) _)).trans (seed_contrast E H lo)
    unfold γ η
    rw [Real.exp_log (by norm_num)]
    nlinarith only [c,Nat.cast_nonneg (α:=ℝ) H.card]
  obtain ⟨S,prot,rank,_,rad,shell,outer⟩ := common_anchor T (A E) E.I
    (seedState E.seed).contained E.inside (J s) (2^b E H)
  have ip : 0<(E.I.card:ℝ) := by exact_mod_cast E.live.card_pos
  have epc : 0<(T.sample.window.card:ℝ) := by exact_mod_cast T.sample.window_nonempty.card_pos
  have r0 := (RealShiftLaw.reach_monotone S.window E.I S.window_nonempty (Nat.zero_le (3*2^b E H)))
  have rp : 0<((AdditivePath.reach S.window E.I (3*2^b E H)).card:ℝ) := by exact_mod_cast (E.live.mono r0).card_pos
  have recv : Real.log ((AdditivePath.reach S.window E.I (3*2^b E H)).card:ℝ)-
      entropy (uniform E.I E.live).val ≤ P s := by
    have t := Real.log_le_log rp outer
    have cost := E.cost
    rw [Real.log_mul (by norm_num) epc.ne'] at t
    rw [Real.log_div epc.ne' ip.ne'] at cost
    rw [entropy_uniform]
    have two := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    unfold P
    linarith
  obtain ⟨out,R,fine,rankV,sub,vr,floor,fee⟩ := select_window S prot (A E) H E.I (seedState E.seed).live hH
    (uniform E.I E.live) (uniform_supported E.I E.live) (J s) wp ep e1 (P:=P s) (by unfold P; positivity) ηp η1 γp
    (by linarith [s.profile.deficit_nonneg] : 1≤2+s.profile.deficit)
    (by unfold J; linarith only [js] : 2+s.profile.deficit<(2:ℝ)^J s) (seed_cap E) (seed_hit E H).symm.le f shell recv
  have sr : S.rank=s.frame.rank := rank
  refine ⟨S,out,R,sr,?_,fine,sr ▸ rankV,sub,vr,floor,fee,?_⟩
  · rw [rank]
    exact rad
  · have h := RichPhysical.parent_peak s (seedState E.seed) out.frame out.center E.seed.center
      (seed_retained E.seed) (seed_embed E.seed)
    simp only [RichPhysical.uniform_mask] at h
    unfold peak
    rw [smooth_val,RichExtraction.conv_comm]
    exact h

end R3.ModerateSeed
