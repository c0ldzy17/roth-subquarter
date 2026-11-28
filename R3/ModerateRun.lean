import R3.ModerateHorizon
import R3.ModerateEnvelope
import R3.FinePosteriorTransfer
import R3.AdaptiveTrialSelection
import R3.ModeratePhysicalPrice

/-! Successive weighted calls, with one anchor and one original source.
A returned frame pays for its own original-density gain. -/
open Finset
open scoped Pointwise
namespace R3.ModerateTrial
open RealShiftLaw AdaptiveEntropy PhysicalChart WeightedWindow AdaptiveWindowTransfer AdditivePath
variable {n : ℕ} [NeZero n]

structure Running (S : Frame n) (p q : Law (ZMod n)) (A H : Finset (ZMod n)) (W κ e : ℝ) where
  prior : Law (ZMod n)
  mark : Finset (ZMod n)
  same : mark.card=H.card
  index : ℕ
  cap : ℝ
  cap_floor : 1≤cap
  supported : Supported (p.smooth prior) (reach S.window A index)
  budget : Real.log (2*W)-entropy (p.smooth prior).val≤cap
  retained : κ-2*(index:ℝ)*e≤RealShiftLaw.hit (p.smooth prior) q (EntropyLevel.marked mark)

structure Output (n : ℕ) where
  frame : Frame n
  center : ZMod n

noncomputable def peak (p : Law (ZMod n)) (W : ℝ) (out : Output n) : ℝ :=
  W*(p.smooth (uniform out.frame.window out.frame.window_nonempty)).val out.center

def Realizes {S : Frame n} {p q : Law (ZMod n)} {A H : Finset (ZMod n)} {W κ e : ℝ}
    (b : ℕ) (P η γ : ℝ) (st : Running S p q A H W κ e) (out : Output n)
    (u : Running S p q A H W κ e) : Prop :=
  u.index=st.index+1 ∧ FinePhysicalShell.Fine out.frame ∧
  out.frame.rank≤S.rank+fee b P st.cap e ∧ out.frame.window⊆S.window ∧
  out.frame.radius=min (S.radius/(PhaseFrame.divisor S.rank (fee b P st.cap e) (tolerance e):ℝ))
     (PhaseFrame.newRadius (tolerance e) (fee b P st.cap e))/2 ∧
  γ≤Real.log (η*peak p W out)

private theorem index_trace {S : Frame n} {p q : Law (ZMod n)} {A H : Finset (ZMod n)}
    {W κ e P η γ : ℝ} {b j : ℕ} {s u : Running S p q A H W κ e}
    (tr : PromotionSchedule.Trace (AdaptiveTrialSelection.Step (Realizes b P η γ)) j s u) :
    u.index=s.index+j := by
  induction tr with
  | nil => simp
  | snoc path step ih =>
    obtain ⟨out,edge⟩ := step
    rw [edge.1,ih,Nat.add_assoc]

/-- Purely physical finite inputs. The source shell and receiver budget are
provided by the common anchor. The floor is expressed using the incoming
marked hit and its true original cardinality. -/
theorem select_after (S : Frame n) (hs : DensePhysical.Protected S)
    (A H I : Finset (ZMod n)) (ha : A.Nonempty) (hH : H.Nonempty)
    (X : Finset (ZMod n)) (past q : Law (ZMod n))
    (xp : Supported ((uniform A ha).smooth past) X) (qs : Supported q I) (J : ℕ) {W κ e P η γ c : ℝ}
    (wp : 0<W) (he : 0<e) (he1 : e≤1) (hP : 0≤P)
    (hη : 0<η) (hη1 : η≤1) (hγ : 0<γ) (hc : 1≤c) (cs : c<(2:ℝ)^J)
    (init : Real.log (2*W)-Real.log A.card≤c)
    (first : κ≤RealShiftLaw.hit ((uniform A ha).smooth past) q (EntropyLevel.marked H))
    (floor : Real.exp γ*(H.card:ℝ)≤η*(κ-2*(J:ℝ)*e)*W)
    (shell : ∀ i≤J, ((reach S.window (reach S.window X i) (2*2^time A H e+1)).card:ℝ)≤2*W)
    (receiver : Real.log ((reach S.window I (3*2^time A H e)).card:ℝ)-entropy q.val≤P) :
    ∃ (out : Output n) (R : ℕ), FinePhysicalShell.Fine out.frame ∧
      out.frame.rank≤S.rank+R ∧ out.frame.window⊆S.window ∧
      out.frame.radius=min (S.radius/(PhaseFrame.divisor S.rank R (tolerance e):ℝ))
        (PhaseFrame.newRadius (tolerance e) R)/2 ∧
      γ≤Real.log (η*peak (uniform A ha) W out) ∧
      (R:ℝ)≤2*(1+(1+Real.log (2/η))/γ)*ModeratePhysicalPrice.unitFee (time A H e) P e*
        Real.log (η*peak (uniform A ha) W out) := by
  classical
  let p := uniform A ha
  have entStart : Real.log (2*W)-entropy (p.smooth past).val≤c := by
    have h := entropy_smooth p past
    change entropy (uniform A ha).val ≤ entropy (p.smooth past).val at h
    rw [entropy_uniform] at h
    linarith
  let start : Running S p q X H W κ e :=
    ⟨past,H,rfl,0,c,hc,xp,entStart,
      by simpa only [Nat.cast_zero,mul_zero,zero_mul,sub_zero] using first⟩
  let b := time A H e
  let D := ModeratePhysicalPrice.unitFee b P e
  let K := 1+(1+Real.log (2/η))/γ
  let call := Realizes (S:=S) (p:=p) (q:=q) (A:=X) (H:=H) (W:=W) (κ:=κ) (e:=e) b P η γ
  let price := fun (s : Running S p q X H W κ e) (_ : Output n) (_ : Running S p q X H W κ e) =>
    (fee b P s.cap e:ℝ)
  let gain := fun (_ : Running S p q X H W κ e) (out : Output n) (_ : Running S p q X H W κ e) =>
    Real.log (η*peak p W out)
  obtain ⟨j,hj,st,out,nx,path,chosen,aff⟩ := AdaptiveTrialSelection.select_from_calls call start
    Running.cap price gain (J:=J) (K:=K) (D:=D) (ModeratePhysicalPrice.unitFee_nonneg b hP) hc cs (by
      intro i il s tr
      have idx : s.index=i := by simpa [start] using index_trace tr
      let u := p.smooth s.prior
      have hidx : s.index≤J := by omega
      have reachSize := shell s.index hidx
      have nonempty := (support_nonempty u s.supported).mono (reach_monotone S.window _ S.window_nonempty
        (Nat.zero_le (2*2^b+1)))
      have ent : Real.log ((reach S.window (reach S.window X s.index) (2*2^b+1)).card:ℝ)
          -entropy u.val ≤ s.cap := by
        have amt := Real.log_le_log (by exact_mod_cast nonempty.card_pos : (0:ℝ)<_) reachSize
        have budget := s.budget
        linarith only [amt,budget]
      obtain ⟨V,fine,rank,sub,rad,a,ret⟩ := fine_transfer S hs u q (reach S.window X s.index) I s.mark
        s.supported qs he he1 hP (lt_of_lt_of_le zero_lt_one s.cap_floor) b
        (fixed_cutoff A H s.mark ha s.prior he s.same) ent receiver
      rw [←hit_mass] at ret
      let v := uniform V.window V.window_nonempty
      have keep : κ-2*((s.index+1:ℕ):ℝ)*e ≤ ∑ y∈s.mark,
          (((u.smooth q).smooth v).val (y-a)) := by
        push_cast
        nlinarith only [ret,s.retained]
      obtain ⟨z,_,cap,cmp,continued,history⟩ := trial p s.prior q V s.mark a keep
      let o : Output n := ⟨V,z⟩
      let G := peak p W o
      have gp : 0≤G := mul_nonneg wp.le ((p.smooth v).nonneg z)
      have gm : Real.exp γ ≤ η*G := by
        apply (le_of_mul_le_mul_right _ (by exact_mod_cast hH.card_pos : (0:ℝ)<H.card))
        rw [s.same] at cmp
        have c' : κ-2*(J:ℝ)*e ≤ κ-2*((s.index+1:ℕ):ℝ)*e := by
          have h : ((s.index+1:ℕ):ℝ)≤J := by exact_mod_cast (show s.index+1≤J by omega)
          nlinarith only [mul_le_mul_of_nonneg_right h he.le]
        have f := mul_le_mul_of_nonneg_left (c'.trans cmp) (mul_nonneg hη.le wp.le)
        change _ ≤ η*(W*(p.smooth v).val z)*(H.card:ℝ)
        nlinarith only [floor,f]
      have gg : γ≤Real.log (η*G) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) gm
      have gg1 : 1≤G := by
        have g := (Real.one_le_exp hγ.le).trans gm
        nlinarith only [g,mul_le_mul_of_nonneg_right hη1 gp]
      have gp' : 0<G := lt_of_lt_of_le zero_lt_one gg1
      have cap1 : 1≤1+Real.log (2*G) := by
        linarith [Real.log_nonneg (by linarith : (1:ℝ)≤2*G)]
      have newEnt : Real.log (2*W)-entropy (u.smooth v).val≤1+Real.log (2*G) := by
        have lim (x : ZMod n) : (u.smooth v).val x≤G/W := by
          have hx := cap x
          change _ ≤ W*(p.smooth v).val z/W
          rwa [mul_div_cancel_left₀ _ wp.ne']
        have h := RichExtraction.entropy_lower_of_cap (u.smooth v).val (u.smooth v).nonneg
          (u.smooth v).total (div_pos gp' wp) lim
        rw [Real.log_div gp'.ne' wp.ne'] at h
        rw [Real.log_mul (by norm_num) wp.ne',Real.log_mul (by norm_num) gp'.ne']
        linarith
      let nx : Running S p q X H W κ e :=
        ⟨s.prior.smooth v,shiftMark s.mark a,(shiftMark_card ..).trans s.same,
          s.index+1,1+Real.log (2*G),cap1,by rw [←history]; exact next_support u V S X _ s.supported sub,
          by rw [←history]; exact newEnt,by rw [←history]; exact continued⟩
      refine ⟨o,nx,⟨rfl,fine,rank,sub,rad,gg⟩,
        ModeratePhysicalPrice.fee_le_cap b hP (by linarith [s.cap_floor]) he s.cap_floor le_rfl,
        AdaptiveTrialSelection.cap_of_peak hη hη1 hγ gp' gg le_rfl,cap1⟩)
  exact ⟨out,fee b P st.cap e,chosen.2.1,chosen.2.2.1,chosen.2.2.2.1,chosen.2.2.2.2.1,
    chosen.2.2.2.2.2,aff⟩

theorem select_window (S : Frame n) (hs : DensePhysical.Protected S)
    (A H I : Finset (ZMod n)) (ha : A.Nonempty) (hH : H.Nonempty)
    (q : Law (ZMod n)) (qs : Supported q I) (J : ℕ) {W κ e P η γ c : ℝ}
    (wp : 0<W) (he : 0<e) (he1 : e≤1) (hP : 0≤P)
    (hη : 0<η) (hη1 : η≤1) (hγ : 0<γ) (hc : 1≤c) (cs : c<(2:ℝ)^J)
    (init : Real.log (2*W)-Real.log A.card≤c)
    (first : κ≤RealShiftLaw.hit (uniform A ha) q (EntropyLevel.marked H))
    (floor : Real.exp γ*(H.card:ℝ)≤η*(κ-2*(J:ℝ)*e)*W)
    (shell : ∀ i≤J, ((reach S.window (reach S.window A i) (2*2^time A H e+1)).card:ℝ)≤2*W)
    (receiver : Real.log ((reach S.window I (3*2^time A H e)).card:ℝ)-entropy q.val≤P) :
    ∃ (out : Output n) (R : ℕ), FinePhysicalShell.Fine out.frame ∧
      out.frame.rank≤S.rank+R ∧ out.frame.window⊆S.window ∧
      out.frame.radius=min (S.radius/(PhaseFrame.divisor S.rank R (tolerance e):ℝ))
        (PhaseFrame.newRadius (tolerance e) R)/2 ∧
      γ≤Real.log (η*peak (uniform A ha) W out) ∧
      (R:ℝ)≤2*(1+(1+Real.log (2/η))/γ)*ModeratePhysicalPrice.unitFee (time A H e) P e*
        Real.log (η*peak (uniform A ha) W out) := by
  let δ := uniform ({0}:Finset (ZMod n)) (singleton_nonempty 0)
  have id : (uniform A ha).smooth δ=uniform A ha := law_ext (smooth_origin _)
  apply select_after S hs A H I ha hH A δ q (by rw [id]; exact uniform_supported A ha) qs J
    wp he he1 hP hη hη1 hγ hc cs init _ floor shell receiver
  rwa [id]

end R3.ModerateTrial
