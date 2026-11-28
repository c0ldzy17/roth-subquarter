import R3.PhysicalFullEpoch

/-! Uniform parameters and genuine witnesses for every rich outcome of a physical epoch. -/
open Finset R3.RealShiftLaw R3.ColdPhysicalState R3.MixedMoment R3.PromotionSchedule
open R3.PhysicalUpperDescent R3.RichExtraction R3.PhysicalRepeatCarrier
namespace R3.EpochMark
variable {n : ℕ} [NeZero n]

noncomputable def xmin (B c : ℝ) := min (c/16) (1/(16*(B+1)))

structure RichCall (ν : Law (ZMod n)) (W K B c δ L : ℝ) (H : ℕ) (s : Node n) where
  j : ℕ
  T : Finset (ZMod n)
  t : ℝ
  q : ℝ
  d : ℝ
  x : ℝ
  live : T.Nonempty
  cutoff_le : cutoff B δ L-1 < (j:ℝ)
  jK : (j:ℝ)≤K
  level : ∀ z∈T,Real.exp (j:ℝ)≤W*(s.law ν).val z
  size : Real.log (W/T.card)≤(t+1)*(j:ℝ)
  lowOrder : 2≤t
  boundOrder : t≤B
  conjugate : 1+c≤q
  gap : c/16≤d
  minSlope : xmin B c≤x
  maxSlope : x≤1
  z : Choice s.C H s.o T W s.P K j x q d ν.val
  rich : Real.log (W/T.card)-j+d*j≤ energy W (q/(q-1)) (conv (normalize (mask T)) z.ξ)

def ModerateAt (ν : Law (ZMod n)) (W t c a₀ δ L : ℝ) (s : Node n) : Prop :=
  (∃ i≤steps t, let v := descend t i
    2<v ∧ a₀≤energy W v (s.law ν).val ∧ Moderate ν W v a₀ (cutoff v δ L) s) ∨
  (a₀≤energy W 2 (s.law ν).val ∧ PhysicalColdCross.Moderate ν W a₀ (cutoff (1+c) δ L) s) ∨
  (a₀≤PhysicalColdRepeat.strength ν W c s ∧ PhysicalColdRepeat.Moderate ν W c a₀ (cutoff (1+c) δ L) s)

theorem cutoff_mono {t B δ L : ℝ} (hp : 0<t) (ht : t≤B) (hd : 0≤δ) (hl : 1≤L) :
    cutoff B δ L≤cutoff t δ L := by
  unfold cutoff
  exact div_le_div_of_nonneg_left (mul_nonneg hd (Real.log_nonneg hl)) (by positivity) (by linarith)

theorem select {ν : Law (ZMod n)} {W K t B c a₀ δ L : ℝ} {H : ℕ} {s : Node n}
    (t2 : 2≤t) (tB : t≤B) (hc : 0<c) (hc1 : c≤1) (hd : 0≤δ) (hl : 1≤L)
    (h : PhysicalFullEpoch.Mark ν W K t c a₀ δ L H s) :
    ModerateAt ν W t c a₀ δ L s ∨ Nonempty (RichCall ν W K B c δ L H s) := by
  have B2 := t2.trans tB
  have cB : 1+c≤B := by linarith only [hc1,B2]
  have cp : 0<1+c := by linarith
  have cut := cutoff_mono cp cB hd hl
  rcases h with ⟨i,hi,vi,energy0,m|r⟩|⟨energy0,m|r⟩|⟨energy0,m|r⟩
  · exact Or.inl (Or.inl ⟨i,hi,vi,energy0,m⟩)
  · let v := descend t i
    have v2 : 2<v := vi
    have vB : v≤B := max_le B2 (by have : 0≤(i:ℝ) := Nat.cast_nonneg _; linarith)
    have q2 : 2≤order v := le_max_left ..
    have qB : order v≤B+1 := max_le (by linarith) (by linarith only [vB])
    have minh : xmin B c ≤ slopeFee v := (min_le_right ..).trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left qB (by norm_num)))
    obtain ⟨j,T,live,ju,jK,level,sz,z,rich⟩ := r
    refine Or.inr ⟨⟨j,T,v,order v,1/16,slopeFee v,live,?_,jK,fun y h=>(level y h).1,sz.2,
      v2.le,vB,by linarith only [q2,hc1],by linarith,minh,?_,z,?_⟩⟩
    · exact (sub_le_sub_right (cutoff_mono (by linarith only [v2]) vB hd hl) 1).trans_lt ju
    · unfold slopeFee
      apply (div_le_iff₀ (by positivity)).2
      linarith only [q2]
    · linarith only [rich]
  · exact Or.inl (Or.inr (Or.inl ⟨energy0,m⟩))
  · obtain ⟨j,T,live,ju,jK,level,sz,z,rich⟩ := r
    refine Or.inr ⟨⟨j,T,2,1+c,c/16,c/16,live,(sub_le_sub_right cut 1).trans_lt ju,jK,
      fun y h=>(level y h).1,by simpa only [show (2:ℝ)+1=3 by norm_num] using sz.2,le_rfl,B2,le_rfl,le_rfl,
      min_le_left ..,by linarith,z,?_⟩⟩
    rw [show 1+c-1=c by ring]
    linarith only [rich]
  · exact Or.inl (Or.inr (Or.inr ⟨energy0,m⟩))
  · obtain ⟨j,T,live,ju,jK,level,sz,z,rich⟩ := r
    refine Or.inr ⟨⟨j,T,2,1+c,c/16,1/2,live,(sub_le_sub_right cut 1).trans_lt ju,jK,
      fun y h=>(level y h).1,by simpa only [show (2:ℝ)+1=3 by norm_num] using sz.2,le_rfl,B2,le_rfl,le_rfl,
      (min_le_left ..).trans (by linarith only [hc1] : c/16≤1/2),by norm_num,z,?_⟩⟩
    rw [show 1+c-1=c by ring]
    linarith only [rich]
end R3.EpochMark
