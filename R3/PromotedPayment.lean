import R3.PromotedTransfer

/-! Charging the terminal moderate frame to its actual gain while keeping
the previously accumulated radius cost of the active carrier. -/
namespace R3.PromotedModerate
open PhysicalChart SparseFirstLevel SampleGeometryCost ModerateTrial RealShiftLaw
open ModerateSeed (A J η γ multiplier budget payment)

variable {N : ℕ} {s : State (2*N+1)}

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
  have cap := ModerateSeed.seed_cap E
  rw [←Real.log_div (by positivity) ap.ne'] at cap
  have c := Real.exp_le_exp.mpr cap
  rw [Real.exp_log (div_pos (by positivity) ap)] at c
  change η*peak p E.W o≤_
  change peak p E.W o≤_ at bound
  have pp := mul_nonneg wp.le (div_nonneg (by norm_num : (0:ℝ)≤1) ap.le)
  have eq : 2*E.W/(A E).card=2*(E.W*(1/(A E).card)) := by ring
  rw [eq] at c
  linarith only [h,bound,c,pp]

theorem terminal_width (S V : Frame (2*N+1)) (R : ℕ) {e : ℝ} (he : 0<e) (he1 : e≤1)
    (rank : V.rank≤S.rank+R)
    (rad : V.radius=min (S.radius/(PhaseFrame.divisor S.rank R (WeightedWindow.tolerance e):ℝ))
      (PhaseFrame.newRadius (WeightedWindow.tolerance e) R)/2) :
    V.logWidth≤S.logWidth+154*Real.log ((S.rank:ℝ)+2)+Real.log 24000000000000+
      Real.log (1+(0:ℝ))+2*Real.log ((R:ℝ)+1)+Real.log constRadius+Real.log (1/e) := by
  have w := WeightedWindow.width_price S V R he he1 rank rad
  have cf : 0<constRadius := by unfold constRadius; positivity
  have eq : WeightedWindow.widthFactor S.rank R e=((constRadius*((S.rank:ℝ)+2)^2)*((R:ℝ)+1))*(1/e) := by
    unfold constRadius WeightedWindow.widthFactor; ring
  rw [eq,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul cf.ne' (by positivity),Real.log_pow] at w
  have ld : 0≤Real.log ((S.rank:ℝ)+2) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) S.rank; linarith)
  have li : 0≤Real.log 24000000000000 := Real.log_nonneg (by norm_num)
  norm_num only [add_zero,Real.log_one,Nat.cast_ofNat] at *
  linarith only [w,ld,li]

theorem pay (E : Entry s) (o : Output (2*N+1)) (S : Frame (2*N+1)) (R : ℕ)
    {K v ε e C : ℝ} (k1 : 1≤K) (vp : 0<v) (slack : 5*v≤3*(ε/20))
    (ep : 0<e) (e1 : e≤1) (c0 : 0≤C)
    (dpos : 1≤s.frame.rank) (rankS : S.rank=s.frame.rank)
    (pre : S.logWidth≤s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2)
    (fine : FinePhysicalShell.Fine o.frame) (rank : o.frame.rank≤s.frame.rank+R)
    (rad : o.frame.radius=min (S.radius/(PhaseFrame.divisor S.rank R (WeightedWindow.tolerance e):ℝ))
        (PhaseFrame.newRadius (WeightedWindow.tolerance e) R)/2)
    (err : 1/e≤K*(2+s.profile.deficit)^(v+1))
    (floor : γ≤Real.log (η*peak (uniform (A E) (seedState E.seed).live) E.W o))
    (f : (R:ℝ)≤(multiplier*K)*(2+s.profile.deficit)^(2+5*v)*
      Real.log (η*peak (uniform (A E) (seedState E.seed).live) E.W o))
    (hit : η*peak (uniform (A E) (seedState E.seed).live) E.W o ≤
      (s.frame.window.card:ℝ)*RichExtraction.conv (Bohr.uniform s.A) (Bohr.uniform o.frame.window)
        (o.center+E.seed.center)) :
    ∃ V : Frame (2*N+1), FinePhysicalShell.Fine V ∧ GainOn s V (payment K v + C) γ ε := by
  let out := o
  let L := 2+s.profile.deficit
  have l2 : 2≤L := by dsimp [L]; linarith [s.profile.deficit_nonneg]
  have lp : 0<L := by linarith
  have l1 : 1≤L := by linarith
  have k0 : 0≤K := by linarith
  have bk : K≤budget K := by unfold budget; nlinarith only [mul_nonneg ModerateSeed.multiplier_pos.le k0]
  have b1 : 1≤budget K := k1.trans bk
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
  change (R:ℝ)≤(multiplier*K)*L^(2+5*v)*Real.log g at f
  have Rcap : (R:ℝ)+1≤budget K*L^(3+5*v) := by
    have pf : 1≤L^(3+5*v) := Real.one_le_rpow l1 (by linarith)
    have z := mul_le_mul_of_nonneg_left hi (show 0≤(multiplier*K)*L^(2+5*v) by positivity [ModerateSeed.multiplier_pos])
    have eq : L^(2+5*v)*L = L^(3+5*v) := by
      rw [←Real.rpow_add_one lp.ne']; congr 1; ring
    change _≤(multiplier*K+K+20)*L^(3+5*v)
    rw [show multiplier*K*L^(2+5*v)*L=multiplier*K*(L^(2+5*v)*L) by ring,eq] at z
    nlinarith only [f,z,pf,mul_nonneg k0 (Real.rpow_nonneg lp.le (3+5*v))]
  have width := pay_width S out.frame 0 R (rankS ▸ dpos) l2 b1 ep
    (show 0≤v+1 by linarith) (show 0≤3+5*v by linarith)
    (by norm_num; nlinarith only [l2,b1,mul_le_mul_of_nonneg_right b1 lp.le]) Rcap
    (err.trans (mul_le_mul_of_nonneg_right bk (Real.rpow_nonneg lp.le _)))
    (by simpa only [Nat.cast_zero] using terminal_width S out.frame R ep e1 (rankS ▸ rank) rad)
  rw [rankS] at width
  let δ := Bohr.uniform ({0}:Finset (ZMod (2*N+1)))
  refine ⟨out.frame,fine,δ,out.center+E.seed.center,g,EntropyLevel.uniform_nonneg _,
    Bohr.uniform_mass _ (Finset.singleton_nonempty _),gp,floor,?_,?_,?_⟩
  · rw [RichExtraction.conv_comm _ δ]
    simpa [RichExtraction.conv,δ,Bohr.uniform] using hit
  · have rk : (out.frame.rank:ℝ) ≤ (s.frame.rank:ℝ)+R := by exact_mod_cast rank
    apply (show (out.frame.rank:ℝ)-s.frame.rank≤R by linarith only [rk]).trans
    apply f.trans
    apply mul_le_mul_of_nonneg_right _ gl
    have kw : multiplier*K≤payment K v+C := by
      have w := le_max_left (multiplier*K) (widthPrice (budget K) (v+1) (3+5*v))
      change multiplier*K ≤ max _ _+C
      linarith only [w,c0]
    exact mul_le_mul kw (Real.rpow_le_rpow_of_exponent_le l1 (by linarith only [slack]))
      (Real.rpow_nonneg lp.le _) ((mul_nonneg ModerateSeed.multiplier_pos.le k0).trans kw)
  · have w2 : widthPrice (budget K) (v+1) (3+5*v) ≤ payment K v := le_max_right .. 
    have m := mul_le_mul_of_nonneg_right w2 (sq_nonneg (Real.log (2+(s.frame.rank:ℝ)*(2+s.profile.deficit))))
    change S.logWidth ≤ s.frame.logWidth+C*Real.log (2+(s.frame.rank:ℝ)*(2+s.profile.deficit))^2 at pre
    change out.frame.logWidth≤s.frame.logWidth+(payment K v+C)*Real.log (2+(s.frame.rank:ℝ)*(2+s.profile.deficit))^2
    dsimp only [L] at width
    nlinarith only [pre,width,m]

end R3.PromotedModerate
