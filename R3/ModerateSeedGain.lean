import R3.ModerateSeed
import R3.ModerateWidth

/-! A measured, fine local exit on the parent arithmetic state.
Only explicit scalar scale comparisons are needed. -/
open Finset
namespace R3.ModerateSeed
open PhysicalChart SparseFirstLevel SampleGeometryCost ModerateTrial RealShiftLaw

variable {N : ℕ} {s : State (2*N+1)}

noncomputable def multiplier : ℝ := 2*(1+(1+Real.log (2/η))/γ)
noncomputable def budget (K : ℝ) : ℝ := multiplier*K+K+20
noncomputable def payment (K v : ℝ) : ℝ :=
  max (multiplier*K) (widthPrice (budget K) (v+1) (3+5*v))

theorem multiplier_pos : 0<multiplier := by
  have gp : 0<γ := Real.log_pos (by norm_num)
  have hr : 0≤Real.log (2/η) := Real.log_nonneg (by norm_num [η])
  unfold multiplier
  positivity

theorem set_ratio (E : Entry s) (H : Finset (ZMod (2*N+1)))
    (lo : ∀x∈H, Real.exp (Real.log (17/16:ℝ)/2)≤E.response x) :
    ((H.card:ℝ)/(A E).card) ≤ 2*Real.exp (2+s.profile.deficit) := by
  have wp : 0<E.W := Nat.cast_pos.mpr E.seed.layout.wide.out.window_nonempty.card_pos
  have ap : 0<((A E).card:ℝ) := Nat.cast_pos.mpr (seedState E.seed).live.card_pos
  have non : 0≤Real.log (17/16:ℝ)/2 := by have := Real.log_nonneg (by norm_num : (1:ℝ)≤17/16); linarith
  have cnt := (mul_le_mul_of_nonneg_right (Real.one_le_exp non) (Nat.cast_nonneg (α:=ℝ) H.card)).trans
    (seed_contrast E H lo)
  have bound := (mul_le_mul_of_nonneg_right (hit_bounds E H).2 wp.le)
  have hw : (H.card:ℝ)≤E.W := by linarith only [cnt,bound]
  have cap := seed_cap E
  rw [←Real.log_div (by positivity) ap.ne'] at cap
  have c := Real.exp_le_exp.mpr cap
  rw [Real.exp_log (div_pos (by positivity) ap)] at c
  nlinarith only [div_le_div_of_nonneg_right hw ap.le,c, Real.exp_pos (2+s.profile.deficit),
    show 2*E.W/(A E).card=2*(E.W/(A E).card) by ring]

private theorem peak_cap (E : Entry s) (o : Output (2*N+1)) :
    η*peak (uniform (A E) (seedState E.seed).live) E.W o ≤ Real.exp (2+s.profile.deficit) := by
  have wp : 0<E.W := Nat.cast_pos.mpr E.seed.layout.wide.out.window_nonempty.card_pos
  have ap : 0<((A E).card:ℝ) := Nat.cast_pos.mpr (seedState E.seed).live.card_pos
  let p := uniform (A E) (seedState E.seed).live
  have pc (z) : p.val z≤1/((A E).card:ℝ) := by
    by_cases h : z ∈ A E <;> simp [p,uniform,Bohr.uniform,h,one_div,ap.le]
  let v := uniform o.frame.window o.frame.window_nonempty
  have bound := mul_le_mul_of_nonneg_left (smooth_cap p v pc o.center) wp.le
  have g0 : 0≤peak p E.W o := mul_nonneg wp.le ((p.smooth v).nonneg _)
  have h := mul_le_mul_of_nonneg_right (by norm_num [η] : η≤1) g0
  have cap := seed_cap E
  rw [←Real.log_div (by positivity) ap.ne'] at cap
  have c := Real.exp_le_exp.mpr cap
  rw [Real.exp_log (div_pos (by positivity) ap)] at c
  change η*peak p E.W o≤_
  change peak p E.W o≤_ at bound
  have pp := mul_nonneg wp.le (div_nonneg (by norm_num : (0:ℝ)≤1) ap.le)
  have eq : 2*E.W/(A E).card=2*(E.W*(1/(A E).card)) := by ring
  rw [eq] at c
  linarith only [h,bound,c,pp]

theorem pay (E : Entry s) (H : Finset (ZMod (2*N+1))) (hH : H.Nonempty)
    (hp : 0<κ E H) (lo : ∀x∈H, Real.exp (Real.log (17/16:ℝ)/2)≤E.response x)
    {K v ε : ℝ} (k1 : 1≤K) (vp : 0<v) (slack : 5*v≤3*(ε/20))
    (dpos : 1≤s.frame.rank)
    (unit : ModeratePhysicalPrice.unitFee (b E H) (P s) (e E H) ≤ K*(2+s.profile.deficit)^(2+5*v))
    (err : 1/(e E H)≤K*(2+s.profile.deficit)^(v+1))
    (time_cap : ((2^b E H:ℕ):ℝ)≤K*(2+s.profile.deficit)) :
    ∃ V : Frame (2*N+1), FinePhysicalShell.Fine V ∧ GainOn s V (payment K v) γ ε := by
  let L := 2+s.profile.deficit
  have l2 : 2≤L := by dsimp [L]; linarith [s.profile.deficit_nonneg]
  have lp : 0<L := by linarith
  have l1 : 1≤L := by linarith
  have k0 : 0≤K := by linarith
  have bk : K≤budget K := by unfold budget; nlinarith only [mul_nonneg multiplier_pos.le k0]
  have b1 : 1≤budget K := k1.trans bk
  obtain ⟨S,out,R,rankS,ar,fine,rank,sub,rad,floor,fee,hit⟩ := select E H hH hp lo
  let G := peak (uniform (A E) (seedState E.seed).live) E.W out
  let g := η*G
  have wp : 0<E.W := Nat.cast_pos.mpr E.seed.layout.wide.out.window_nonempty.card_pos
  have gn : 0≤g := mul_nonneg (by norm_num [η]) (mul_nonneg wp.le (Law.nonneg _ _))
  have γp : 0<γ := Real.log_pos (by norm_num)
  have gp : 0<g := lt_of_le_of_ne gn (fun h => by
    change γ≤Real.log g at floor
    rw [←h,Real.log_zero] at floor
    exact (not_le_of_gt γp) floor)
  have hi : Real.log g≤L := by
    simpa [L,g,G,Real.log_exp] using Real.log_le_log gp (peak_cap E out)
  have gl : 0≤Real.log g := γp.le.trans floor
  have f : (R:ℝ) ≤ (multiplier*K)*L^(2+5*v)*Real.log g := by
    refine fee.trans (mul_le_mul_of_nonneg_right ?_ gl)
    change multiplier*ModeratePhysicalPrice.unitFee _ _ _ ≤ _
    exact (mul_le_mul_of_nonneg_left unit multiplier_pos.le).trans_eq (by ring)
  have Rcap : (R:ℝ)+1≤budget K*L^(3+5*v) := by
    have pf : 1≤L^(3+5*v) := Real.one_le_rpow l1 (by linarith)
    have z := mul_le_mul_of_nonneg_left hi (show 0≤(multiplier*K)*L^(2+5*v) by positivity [multiplier_pos])
    have eq : L^(2+5*v)*L = L^(3+5*v) := by
      rw [←Real.rpow_add_one lp.ne']; congr 1; ring
    change _≤(multiplier*K+K+20)*L^(3+5*v)
    rw [show multiplier*K*L^(2+5*v)*L=multiplier*K*(L^(2+5*v)*L) by ring,eq] at z
    nlinarith only [f,z,pf,mul_nonneg k0 (Real.rpow_nonneg lp.le (3+5*v))]
  obtain ⟨jp,_,js⟩ := ModerateTrialSelection.length_spec (L:=L) lp.le
  have jl : (J s:ℝ) ≤ 9*L := by
    have el := Real.log_le_sub_one_of_pos (by positivity : 0<2*(2+L))
    have ll : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have pr := (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
      (show (ModerateTrialSelection.length L:ℝ)-1 < Real.log (2*(2+L))/Real.log 2 by linarith only [js])
    have ml := mul_le_mul_of_nonneg_left ll (show 0≤(ModerateTrialSelection.length L:ℝ)-1 by
      exact sub_nonneg.mpr (by exact_mod_cast (show 1≤ModerateTrialSelection.length L from jp)))
    change (ModerateTrialSelection.length L:ℝ)≤_
    nlinarith only [pr,ml,el,l2]
  let m := J s+2^b E H
  have ml : 1+(m:ℝ)≤budget K*L := by
    dsimp [m]
    push_cast
    push_cast at time_cap
    change (2:ℝ)^b E H ≤ K*L at time_cap
    unfold budget
    nlinarith only [jl,time_cap,l2,mul_nonneg (mul_nonneg multiplier_pos.le k0) lp.le]
  have je : 0<(J s:ℝ) := by exact_mod_cast jp
  have ep : 0<e E H := div_pos hp (by positivity)
  have ep1 : e E H≤1 := (div_le_iff₀ (by positivity)).2 (by
    have jr : 1≤(J s:ℝ) := by exact_mod_cast (show 1≤J s from jp)
    linarith only [jr,(hit_bounds E H).2])
  have width := pay_width s.frame out.frame m R dpos l2 b1 ep
    (show 0≤v+1 by linarith) (show 0≤3+5*v by linarith) ml Rcap
    (err.trans (mul_le_mul_of_nonneg_right bk (Real.rpow_nonneg lp.le _)))
    (exact_width _ E.seed.layout.sample S _ R m ep ep1 rfl rankS
      (by simpa [add_comm] using SampleGeometryCost.sample_logWidth E.seed.layout) ar rank rad)
  let δ := Bohr.uniform ({0}:Finset (ZMod (2*N+1)))
  refine ⟨out.frame,fine,δ,out.center+E.seed.center,g,EntropyLevel.uniform_nonneg _,
    Bohr.uniform_mass _ (singleton_nonempty _),gp,floor,?_,?_,?_⟩
  · rw [RichExtraction.conv_comm _ δ]
    simpa [RichExtraction.conv,δ,Bohr.uniform] using hit
  · have rk : (out.frame.rank:ℝ) ≤ (s.frame.rank:ℝ)+R := by exact_mod_cast rank
    apply (show (out.frame.rank:ℝ)-s.frame.rank≤R by linarith only [rk]).trans
    apply f.trans
    apply mul_le_mul_of_nonneg_right _ gl
    exact mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le l1 (by linarith))
      (Real.rpow_nonneg lp.le _) (by unfold payment; exact (mul_nonneg multiplier_pos.le k0).trans (le_max_left ..))
  · exact width.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) _)

end R3.ModerateSeed
