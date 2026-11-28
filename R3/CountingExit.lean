import R3.PhysicalChart

/-! A terminal progression count on two polynomially shrunken windows pays the
full terminal profile inequality. All cardinalities are from the actual sets. -/

namespace R3.PhysicalChart

variable {n : ℕ} [NeZero n]

/-- The two counting windows may have fewer coordinates than their parent and
lose a fixed power of its rank in radius. -/
def MinorFrame (B U : Frame n) (k : ℕ) : Prop :=
  U.rank ≤ B.rank ∧ B.radius / (2 + B.rank : ℝ)^k ≤ U.radius

omit [NeZero n] in
private theorem shrink_log {B U : Frame n} {k : ℕ} (h : MinorFrame B U k) :
    Real.log (1+2/U.radius) ≤ ((k:ℝ)+3)*(1+B.logWidth) := by
  let x : ℝ := (2+B.rank : ℝ)/B.radius
  have bd : (0:ℝ) < 2+B.rank := by positivity
  have bx : 2+(B.rank:ℝ) ≤ x := by
    apply (le_div_iff₀ B.radius_pos).2
    simpa using mul_le_mul_of_nonneg_left B.radius_le bd.le
  have one : 1 ≤ x := by
    have hr : (0:ℝ) ≤ B.rank := by positivity
    linarith
  have x0 : 0 < x := by linarith
  have inv : 1/B.radius ≤ x := by
    exact div_le_div_of_nonneg_right (by linarith [show (0:ℝ)≤B.rank by positivity]) B.radius_pos.le
  have hi : 1/U.radius ≤ (2+B.rank:ℝ)^k / B.radius := by
    apply (div_le_div_iff₀ U.radius_pos B.radius_pos).2
    have hw := (div_le_iff₀ (pow_pos bd k)).1 h.2
    linarith only [hw, mul_comm U.radius ((2+B.rank:ℝ)^k)]
  have hxk : 1/U.radius ≤ x^(k+1) := hi.trans (by
    rw [div_eq_mul_inv,pow_succ]
    apply mul_le_mul (pow_le_pow_left₀ bd.le bx k) _ (inv_nonneg.mpr B.radius_pos.le)
      (pow_nonneg x0.le k)
    simpa only [one_div] using inv)
  have big : 1 ≤ x^(k+1) := one_le_pow₀ one
  have major : 1+2/U.radius ≤ 3*x^(k+1) := by
    rw [div_eq_mul_inv, one_mul] at hxk
    rw [div_eq_mul_inv]
    linarith only [hxk,big]
  have ux := U.radius_pos
  have logBound := Real.log_le_log (by positivity : 0 < 1+2/U.radius) major
  rw [Real.log_mul (by norm_num) (pow_pos x0 _).ne',Real.log_pow] at logBound
  have xl : 0 ≤ Real.log x := Real.log_nonneg one
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  change Real.log (1+2/U.radius) ≤ ((k:ℝ)+3)*(1+Real.log x)
  push_cast at logBound
  nlinarith only [hl,logBound,xl,show (0:ℝ)≤k by positivity]

/-- The literal many-progressions alternative on an actual chart. -/
def Many (s : State n) (k : ℕ) : Prop :=
  ∃ U V : Frame n, MinorFrame s.frame U k ∧ MinorFrame s.frame V k ∧
    s.density^3 * (U.window.card:ℝ)*V.window.card ≤
      4*(CyclicExtremizer.progressions s.A).card

theorem terminal_of_many {N : ℕ} (hN : 0<N) (s : State (2*N+1))
    {k : ℕ} {L C : ℝ} (hL : 1 ≤ L) (hdef : s.profile.deficit ≤ L)
    (hC : 6 ≤ C) (hk : 2*((k:ℝ)+3) ≤ C) (h : Many s k) :
    ReachableArithmetic.Terminal s.profile L C (Real.log N) := by
  obtain ⟨U,V,hu,hv,count⟩ := h
  have base := TerminalBohrCount.terminal_of_windows s.A s.free U.freq V.freq U.width V.width
    s.density_pos U.radius_pos V.radius_pos U.fits V.fits count
  simp only [ZMod.card, Fintype.card_fin] at base
  have nc : Real.log N ≤ Real.log (2*N+1 : ℕ) := by
    apply Real.log_le_log (by exact_mod_cast hN)
    exact_mod_cast (by omega : N ≤ 2*N+1)
  have part (W : Frame (2*N+1)) (hw : MinorFrame s.frame W k) :
      W.rank * Real.log (1+2/W.radius) ≤
        (s.frame.rank:ℝ)*(((k:ℝ)+3)*(1+s.frame.logWidth)) := by
    apply mul_le_mul (by exact_mod_cast hw.1) (shrink_log hw)
      (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (by norm_num) W.radius_pos.le))) (by positivity)
  have lim : Real.log N ≤ Real.log 4 + 3*Real.log s.density⁻¹ +
      2*((s.frame.rank:ℝ)*(((k:ℝ)+3)*(1+s.frame.logWidth))) := by
    linarith only [nc.trans base,part U hu,part V hv]
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have dpos : (0:ℝ) ≤ s.frame.rank := by positivity
  have wpos := s.frame.logWidth_nonneg
  have def' : Real.log s.density⁻¹ ≤ L := hdef
  change Real.log N ≤ C*L+C*((s.frame.rank:ℝ)*(1+s.frame.logWidth))
  nlinarith only [lim,h4,hL,def',mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0≤L),
    mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg dpos (by linarith : 0≤1+s.frame.logWidth))]

end R3.PhysicalChart
