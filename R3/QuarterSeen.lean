import R3.QuarterHistory
import R3.EpochModerateGain
open Filter Finset R3.PhysicalChart R3.RealShiftLaw R3.ColdPhysicalState R3.MixedMoment R3.PromotionSchedule
open R3.SparseFirstLevel R3.QuarterEpochBudget R3.PhysicalEpochHistory R3.EpochMark
namespace R3.QuarterHistory
variable {N : ℕ} {s : State (2*N+1)}

structure Seen {E : Entry s} {c δ : ℝ} {M m : ℕ} (r : Run E c δ M m) (ε : ℝ) where
  node : Node (2*N+1)
  i : ℕ
  path : History E.seed.layout (M+1) (r.coldSteps+i) m (PhysicalEntryNode.state E) node r.past
  blocks : Trace (PromotionRadiusClock.Block (M+1) (PromotionRadiusClock.callLength c M (L s) a₀))
    (m+1) (PhysicalEntryNode.state E) node
  reserve : L s^2≤node.P
  allowance : node.P≤QuarterEpochBudget.allowance c a₀ M (L s) (m+1)
  priced : node.P≤(L s)^(2+ε/20)
  mark : ModerateAt (source E r.past) E.W r.t c a₀ δ (L s) node ∨
    Nonempty (RichCall (source E r.past) E.W (QuarterCap.budget (L s) δ m) r.t c δ (L s) (M+1) node)

theorem see {ε c δ : ℝ} (hε : 0<ε) (hc : 0<c) (hc' : c≤1/16)
    (hδ : 0<δ) (M : ℕ) (slope : ((M+1:ℕ):ℝ)*PhysicalFullEpoch.slope c≤ε/40) :
    ∃ L₀ : ℝ, ∀ {N : ℕ} {s : State (2*N+1)} (E : Entry s) (m : ℕ) (r : Run E c δ M m),
      L₀≤L s → m≤M → Nonempty (Seen r ε) := by
  obtain ⟨L₀,h⟩ := eventually_atTop.mp (priced_search hε hc hc' hδ a₀_pos M slope)
  refine ⟨L₀,?_⟩
  intro N s E m r big hm
  have hl : 1≤L s := by unfold L; linarith only [s.profile.deficit_nonneg]
  let K := QuarterCap.budget (L s) δ m
  have ks := QuarterCap.range hl hδ.le m
  have kp : 0<K := mul_pos (zero_lt_one.trans_le hl) (pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _) _)
  have tB := r.order.trans ((ResetOrderEnvelope.monotone c) hm)
  obtain ⟨i,hi,v,tr,base,pr,paid,mark⟩ := h (L s) big m hm r.t (mem_Icc.mpr ⟨r.t2,tB⟩)
    (2*N+1) (source E r.past) r.node (M+1) E.W K E.W_pos ks.1 ks.2 r.low r.price r.strong r.cap
  have B := PromotionRadiusClock.charge_epoch hc hc' kp a₀_pos ks.2 (Nat.cast_le.mpr tB) rfl hi tr
  have out := EpochMark.select (B:=(r.t:ℝ)) (Nat.ofNat_le_cast.mpr r.t2) le_rfl hc
    (by linarith only [hc']) hδ.le hl mark
  exact ⟨⟨v,i,extend_cold r.path tr,r.blocks.snoc B,base,pr,paid,out⟩⟩

theorem moderate_price {L ε P : ℝ} (hl : 1≤L) (he : 0<ε) (h : P≤L^(2+ε/20)) :
    1+P ≤ (1*L^(ε/20))*(1+128*L^2) := by
  rw [Real.rpow_add (zero_lt_one.trans_le hl),Real.rpow_two] at h
  have z := Real.one_le_rpow hl (by positivity : 0≤ε/20)
  have zz := mul_nonneg (sq_nonneg L) (zero_le_one.trans z)
  nlinarith only [z,h,zz]

noncomputable def reject {E : Entry s} {c δ ε : ℝ} {M m : ℕ} {r : Run E c δ M m} (v : Seen r ε)
    (ch : RichCall (source E r.past) E.W (QuarterCap.budget (L s) δ m) r.t c δ (L s) (M+1) v.node)
    (hc : 0<c) (V : Frame (2*N+1)) (guarded : V.window⊆UniformRichLens.guard v.node.C
      (CarrierClock.budget v.node.C.rank (M+1)))
    (cap : ∀ z,E.W*(source E (r.past.smooth (uniform V.window V.window_nonempty))).val z≤
      Real.exp (QuarterCap.budget (L s) δ (m+1)))
    (strong : a₀≤energy E.W (RichOrders.nextOrder ch.t ch.d (RichOrders.degree (ch.q/(ch.q-1))))
      (v.node.law (source E (r.past.smooth (uniform V.window V.window_nonempty)))).val) :
    Run E c δ M (m+1) := by
  have tb : ch.t≤(ResetOrderEnvelope.bound c m:ℝ) := ch.boundOrder.trans (Nat.cast_le.mpr r.order)
  exact ⟨_,v.node,_,_,PhysicalEpochHistory.reject v.path V le_rfl guarded,v.blocks,le_max_left ..,
    ResetOrderEnvelope.next_le m hc tb ch.conjugate ch.gap,cap,strong,v.reserve,v.allowance⟩

end R3.QuarterHistory
