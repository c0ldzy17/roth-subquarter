import R3.QuarterSeen
import R3.QuarterRichInterface
import R3.WidenEpochMark
import R3.FlatCarrierWidth

/-! Use the fixed uniform price for a rich call to finish the loop on actual arithmetic charts. -/
open Filter Finset R3.PhysicalChart R3.RealShiftLaw R3.ColdPhysicalState R3.MixedMoment R3.PromotionSchedule
open R3.SparseFirstLevel R3.QuarterEpochBudget R3.PhysicalEpochHistory R3.EpochMark
namespace R3.QuarterHistory

theorem large_local (fee : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (pay : QuarterRichInterface.Available fee)
    {ε : ℝ} (he : 0<ε) (es : ε≤10) :
    ∃ α C L₀ : ℝ, 0<α ∧ 200≤C ∧ ∀ {N : ℕ} (s : State (2*N+1)), 0<s.frame.rank →
      s.density<α → L₀≤L s → ∀ _E : Entry s, ∃ V,FinePhysicalShell.Fine V ∧ GainOn s V C ModerateSeed.γ ε := by
  let δ := ε/20
  have dp : 0<δ := by dsimp [δ]; positivity
  let M := QuarterCap.count δ
  obtain ⟨c,cp,cs,slope⟩ := QuarterEpochBudget.choose he M
  have c1 : c≤1 := by linarith only [cs]
  let B := ResetOrderEnvelope.bound c M
  let cost := PromotionRadiusClock.price c M a₀
  let clock := PromotionRadiusClock.guardPrice M
  have cost0 := PromotionRadiusClock.price_nonneg (a₀:=a₀) M cp cs
  have b2 : (2:ℝ)≤(B:ℝ) := by exact_mod_cast ResetOrderEnvelope.two_le c M
  have gp : 0<ModerateSeed.γ := Real.log_pos (by norm_num)
  obtain ⟨α,D,ap,d2,moderate⟩ := EpochMark.moderate_gain (M:=1) (δ:=δ) he le_rfl cost0 cp c1 dp.le le_rfl
  obtain ⟨L₁,looking⟩ := see he cp cs dp M slope
  obtain ⟨L₂,heights⟩ := eventually_atTop.mp
    (QuarterCap.large_bins (a₀:=a₀) (γ:=ModerateSeed.γ) (θ:=1-1/4096) b2 cp dp)
  let F := fee B c 1 ε cost clock
  let C := max D F
  refine ⟨α,C,max L₁ L₂,ap,d2.trans (le_max_left ..),?_⟩
  intro N s d1 sparse large E
  have l2 : 2≤L s := by unfold L; linarith only [s.profile.deficit_nonneg]
  have hl : 1≤L s := by linarith only [l2]
  have al : a₀≤L s := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(17/16:ℝ))
    unfold a₀
    linarith only [h,l2]
  apply finish (E:=E) (c:=c) (δ:=δ) (M:=M)
  intro m hm r
  obtain ⟨v⟩ := looking E m r ((le_max_left ..).trans large) hm
  have supp := PhysicalEpochHistory.inputs v.path (by omega)
  obtain ⟨rk,width⟩ := PromotionRadiusClock.from_entry E cp cs a₀_pos al d1 (Nat.succ_le_succ hm) v.blocks
  rcases v.mark with md|⟨ch⟩
  · obtain ⟨V,fv,paid⟩ := moderate d1 sparse E r.past v.node r.t supp.1 supp.2 rk width
      (moderate_price hl he v.priced) md
    exact Or.inl ⟨V,fv,ModerateSeed.enlarge (le_max_left ..) gp.le paid⟩
  obtain ⟨ch⟩ := ch
  have t2 : (2:ℝ)≤r.t := by exact_mod_cast r.t2
  have tb : (r.t:ℝ)≤B := Nat.cast_le.mpr (r.order.trans ((ResetOrderEnvelope.monotone c) hm))
  let w := EpochMark.widen t2 tb dp.le hl ch
  obtain ⟨j1,rprice,capacity⟩ := heights (L s) ((le_max_right ..).trans large)
    (B:ℝ) (w.j:ℝ) (c/16) (by linarith only [b2]) le_rfl le_rfl w.cutoff_le
  have ks := QuarterCap.range hl dp.le m
  have lP : L s≤v.node.P := (by nlinarith only [l2,sq_nonneg (L s-1)] : L s≤L s^2).trans v.reserve
  let J := CarrierClock.budget v.node.C.rank (M+1)
  have time : Real.log ((2*J:ℕ):ℝ)≤clock*Real.log (2+s.profile.rank*(2+s.profile.deficit)) := by
    change Real.log ((2*CarrierClock.budget v.node.C.rank (M+1):ℕ):ℝ)≤_
    rw [rk]
    simpa only [clock,L,State.profile,Nat.cast_mul,Nat.cast_ofNat] using PromotionRadiusClock.guard_log s.frame.rank M d1 l2
  obtain ⟨V,fv,guarded,out⟩ := pay E r.past v.node (M+1) J (CarrierClock.budget_pos ..)
    (m:=1) (ε:=ε) w supp.1 supp.2 cp gp he es j1.le rprice v.priced (w.jK.trans (ks.2.trans lP))
    d1 rk (PromotionRadiusClock.guard_positive M) time width (by norm_num) (by simpa only [one_mul,L] using ks.2)
  rcases out with paid|⟨p',rfl,_,cap,new⟩
  · exact Or.inl ⟨V,fv,ModerateSeed.enlarge (le_max_right ..) gp.le paid⟩
  · right
    have mm : m<M := lt_of_le_of_ne hm (by
      intro eq
      have lim : QuarterCap.budget (L s) δ m≤1 := by rw [eq]; exact QuarterCap.last hl dp
      have top := w.jK.trans lim
      exact (not_le_of_gt j1) top)
    have fresh : a₀≤ch.d*ch.j/2 := capacity.trans (by
      have h := mul_le_mul_of_nonneg_right ch.gap (Nat.cast_nonneg (α:=ℝ) ch.j)
      change (c/16)*(ch.j:ℝ)/2≤ch.d*ch.j/2
      linarith only [h])
    exact ⟨mm,⟨reject v ch cp V guarded (fun z=>by
      rw [QuarterCap.succ]
      exact cap z) (fresh.trans new)⟩⟩

end R3.QuarterHistory
