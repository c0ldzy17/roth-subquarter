import R3.RichChartCoefficients

/-! Charge a measured rich frame while preserving external support guards. -/
open Finset
open scoped Pointwise
namespace R3.UniformRichLens
open RichExtraction RichOrders RichRestart
open PhysicalChart (Frame State GainOn)
variable {n : ℕ} [NeZero n]

noncomputable def decisionConst (c r a s m δ old : ℝ) :=
  let K := RichPhysical.rankCoefficient (rankConst c r) a s r m δ
  max K (old+widthConst (timeConst r a m) (slotConst K m))

set_option maxHeartbeats 1200000 in
/-- Pay a specific trial frame returned by either the direct or the guarded rich call. -/
theorem charge_witness (parent seed : State n) (C V : Frame n) (N : Finset (ZMod n)) (shift : ZMod n)
    (prior aux B : ZMod n→ℝ) (T : Finset (ZMod n))
    {θ P cap j t d γ ε q U D c r Pa a s m old : ℝ}
    (ht : T.Nonempty) (hq : 1<q) (hu : 0<U) (hp : ∀ z,0≤prior z) (ha : ∀ z,0≤aux z)
    (hb : ∀ z,0≤B z) (mp : mass prior=1) (ma : mass aux=1) (mb : mass B=1)
    (np : N.Nonempty)
    (embed : ∀ y∈seed.A, y+shift ∈ parent.A) (hθ : 0<θ) (hγ : 0<γ)
    (keep : θ*parent.density ≤ seed.density) (j1 : 1≤j) (d0 : 0<d)
    (large : 4*(Real.log 32+|Real.log θ|+γ) ≤ d*j)
    (bin : ∀ z∈T, Real.exp j ≤ (seed.frame.window.card:ℝ)*
      conv (conv (normalize (mask seed.A)) prior) aux z)
    (defbin : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ (t+1)*j)
    (rich : Real.log ((seed.frame.window.card:ℝ)/T.card)-j+d*j ≤
      MixedMoment.energy (seed.frame.window.card:ℝ) q (conv (normalize (mask T)) B))
    (pmax : P≤(2+parent.profile.deficit)^(2+ε/20)) (ep : 0<ε) (es : ε≤10)
    (rank1 : 1≤parent.frame.rank) (oldRank : C.rank=parent.frame.rank)
    (width : C.logWidth≤parent.frame.logWidth+old*Real.log (2+parent.profile.rank*(2+parent.profile.deficit))^2)
    (hD : 0<D) (volume : ((T+RichAnchor.buffer C).card:ℝ)≤D*seed.frame.window.card)
    (c0 : 0≤c) (cf : Real.log D≤c) (kr : ((degree q:ℕ):ℝ)+1≤r)
    (outer : Real.log ((N.card:ℝ)*U)≤Pa)
    (pa0 : 0≤Pa) (jcap : j≤cap) (jP : j≤P) (capL : cap≤m*(2+parent.profile.deficit))
    (a0 : 0≤a) (s0 : 0≤s) (m0 : 0≤m)
    (bprice : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ a*j)
    (auxprice : Pa≤s*P*cap/j)
    (bill : frameBill C (batches (gap T B (degree q) (seed.frame.window.card:ℝ)))
      (physicalFee C T N B (degree q) (seed.frame.window.card:ℝ) U) V)
    (restart : Restart (normalize (mask seed.A)) prior aux (normalize (mask V.window))
      (seed.frame.window.card:ℝ) j (d*j) (Real.log ((seed.frame.window.card:ℝ)/T.card)) (degree q)) :
      (GainOn parent V (2*decisionConst c r a s m (ε/20) old) γ ε ∨
      ((∀ y, (seed.frame.window.card:ℝ)*conv (conv (normalize (mask seed.A)) prior)
          (normalize (mask V.window)) y ≤ Real.exp (cap*(2+parent.profile.deficit)^(-(ε/20)))) ∧
        d*j/2 ≤ MixedMoment.energy (seed.frame.window.card:ℝ) (nextOrder t d (degree q))
          (conv (conv (conv (normalize (mask seed.A)) prior) (normalize (mask V.window))) aux))) := by
  let W : ℝ := seed.frame.window.card
  let k := degree q
  let L := 2+parent.profile.deficit
  let b := Real.log (W/(T.card:ℝ))
  let A := MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)
  let R := physicalFee C T N B k W U
  let δ := ε/20
  let K := RichPhysical.rankCoefficient (rankConst c r) a s r m δ
  let C₁ := decisionConst c r a s m δ old
  have w0 : 0<W := by dsimp [W]; exact_mod_cast seed.frame.window_nonempty.card_pos
  have L1 : 1≤L := by dsimp [L]; linarith [parent.profile.deficit_nonneg]
  have del : 0<δ := by dsimp [δ]; linarith
  have k0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have r0 : 0≤r := by change (k:ℝ)+1≤r at kr; linarith
  have K0 : 0≤K := coeff_nonneg a0 s0 m0 r0 del
  have cdom : K≤C₁ := le_max_left _ _
  have c1p : 0≤C₁ := K0.trans cdom
  have src := norm_nonneg (mask_nonneg seed.A)
  have source_mass : mass (normalize (mask seed.A))=1 := normalize_mass (by
    rw [mass_mask]; exact_mod_cast seed.live.card_pos)
  have target_mass : mass (normalize (mask T))=1 := normalize_mass (by
    rw [mass_mask]; exact_mod_cast ht.card_pos)
  have lower : j≤b := height_deficit T _ w0 ht (conv_nonneg (conv_nonneg src hp) ha)
    (by rw [mass_conv,mass_conv,mp,ma,source_mass]; norm_num) bin
  have bp : 0≤b := by linarith
  have thick : b-j+d*j ≤ A := rich.trans (energy_mono _
    (conv_nonneg (norm_nonneg (mask_nonneg T)) hb) (by
      change mass (conv (normalize (mask T)) B)=1
      rw [mass_conv,target_mass,mb,one_mul]) w0 hq (degree_covers q))
  have ap : 0≤A := by nlinarith only [thick,lower,mul_nonneg d0.le (show 0≤j by linarith only [j1])]
  have db : 1≤k := degree_pos hq
  have rankFee : (R:ℝ) ≤ K*P*L^δ*cap := physical_rank_fee C T N B k db w0 hu ht np hb mb
    hD volume c0 cf kr outer pa0 bp ap L1 j1 jcap jP capL a0 s0 m0 del bprice auxprice
  have gaplim : max 0 (gap T B k W) ≤ r*(1+b) := by
    apply max_le (mul_nonneg r0 (by linarith))
    change ((k:ℝ)+1)*(b-A) ≤ _
    exact (mul_le_mul_of_nonneg_left (show b-A≤1+b by linarith) (by positivity)).trans
      (mul_le_mul_of_nonneg_right kr (by linarith))
  have time := chart_time L1 a0 m0 r0 gaplim bprice jcap capL
  have p0 : 0≤P := by linarith only [j1,jP]
  have cap0 : 0≤cap := by linarith only [j1,jcap]
  have slot := chart_slots L1 K0 p0 cap0
    m0 (show δ≤1/2 by dsimp [δ]; linarith) pmax capL rankFee
  have at1 : 1≤timeConst r a m := by
    unfold timeConst
    nlinarith only [mul_nonneg r0 (show 0≤1+a*m by positivity)]
  have ar1 : 1≤slotConst K m := by unfold slotConst; nlinarith only [mul_nonneg K0 m0]
  have wid := width_charge parent C V _ _ at1 ar1 rank1 oldRank bill width time slot
  have wx : V.logWidth ≤ parent.frame.logWidth+C₁*Real.log (2+parent.profile.rank*L)^2 :=
    wid.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) _)
  have fee : (V.rank:ℝ)-parent.frame.rank ≤ C₁*P*L^δ*cap := by
    have rf : (V.rank:ℝ)≤(C.rank:ℝ)+R := by exact_mod_cast bill.2.1
    rw [oldRank] at rf
    apply (show (V.rank:ℝ)-parent.frame.rank ≤ R by linarith only [rf]).trans (rankFee.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cdom p0) (Real.rpow_nonneg (by linarith only [L1]) δ)) cap0
  have l32 := Real.log_nonneg (by norm_num : 1≤(32:ℝ))
  have am := abs_nonneg (Real.log θ)
  have an := neg_le_abs (Real.log θ)
  exact RichPhysical.measured_or_restart parent seed V prior aux shift
    embed hp mp hθ c1p hγ cap0 keep (by linarith only [large,l32,am,an,hγ]) (by linarith only [large,l32,am,an,hγ]) j1 d0 (by linarith only [large,l32,am,hγ])
    defbin pmax fee wx restart

end R3.UniformRichLens
