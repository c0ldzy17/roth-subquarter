import R3.WeightedWindow
import R3.RichPhysical

/-! Explicit logarithmic width loss for the protected posterior refinement.
The inherited-coordinate radius already pays for the added phases. -/

open Finset
namespace R3.WeightedWindow
open PhysicalChart PhaseFrame
variable {n : ℕ}

theorem divisor_formula (d R : ℕ) (ν : ℝ) :
    (divisor d R ν:ℝ)=3072*((d:ℝ)+2)*((R:ℝ)+1)*((d:ℝ)+1)*(⌈40/ν⌉₊:ℝ) := by
  unfold divisor length
  push_cast
  ring

theorem radius_min (S : Frame n) (R : ℕ) {ν : ℝ} (hν : 0<ν) :
    min (S.radius/(divisor S.rank R ν:ℝ)) (newRadius ν R) =
       S.radius/(divisor S.rank R ν:ℝ) := by
  apply min_eq_left
  unfold newRadius
  rw [div_le_div_iff₀ (by exact_mod_cast divisor_pos S.rank R hν) (by positivity)]
  have hc : 40 ≤ (⌈40/ν⌉₊:ℝ)*ν := (div_le_iff₀ hν).mp (Nat.le_ceil (40/ν))
  have hd : 1 ≤ ((S.rank:ℝ)+2)*((S.rank:ℝ)+1) := by
    nlinarith [(Nat.cast_nonneg S.rank : (0:ℝ) ≤ S.rank), sq_nonneg (S.rank:ℝ)]
  have hπ : 8*Real.pi ≤ 40 := by linarith [Real.pi_lt_four]
  have hr : 0 ≤ (R:ℝ)+1 := by positivity
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right S.radius_le
    (by positivity : 0≤8*Real.pi)) hr
  rw [divisor_formula]
  calc
    S.radius * (8*Real.pi*((R:ℝ)+1)) ≤ 8*Real.pi*((R:ℝ)+1) := by linarith only [h]
    _ ≤ 40*((R:ℝ)+1) := mul_le_mul_of_nonneg_right hπ hr
    _ ≤ (⌈40/ν⌉₊:ℝ)*ν*((R:ℝ)+1) := mul_le_mul_of_nonneg_right hc hr
    _ ≤ (3072*(((S.rank:ℝ)+2)*((S.rank:ℝ)+1)))*((⌈40/ν⌉₊:ℝ)*ν*((R:ℝ)+1)) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    _ = _ := by ring

noncomputable def widthFactor (d R : ℕ) (e : ℝ) : ℝ :=
  251904*(64*(1+Real.pi))*((d:ℝ)+2)^2*((R:ℝ)+1)/e

/-- The radius loss is first order both in rank increment and in inverse
hit tolerance, and quadratic in the original protected-anchor rank. -/
theorem radius_price (S V : Frame n) (R : ℕ) {e : ℝ} (he : 0<e) (he1 : e≤1)
    (rad : V.radius=min (S.radius/(divisor S.rank R (tolerance e):ℝ))
      (newRadius (tolerance e) R)/2) :
    S.radius/V.radius ≤ widthFactor S.rank R e := by
  have νp : 0<tolerance e := by dsimp [tolerance]; positivity
  have ν1 : tolerance e ≤ 1 := by
    unfold tolerance
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hn : (⌈40/tolerance e⌉₊:ℝ) ≤ 41/tolerance e := by
    calc _ ≤ 40/tolerance e+1 := (Nat.ceil_lt_add_one (by positivity : 0≤40/tolerance e)).le
         _ ≤ _ := by rw [le_div_iff₀ νp,add_mul,div_mul_cancel₀ _ νp.ne']; linarith
  rw [radius_min S R νp] at rad
  have dpos : 0 < (divisor S.rank R (tolerance e):ℝ) := by exact_mod_cast divisor_pos S.rank R νp
  calc
    S.radius/V.radius = 2*(divisor S.rank R (tolerance e):ℝ) := by
      rw [rad]; field_simp [dpos.ne',S.radius_pos.ne']
    _ = (6144*((S.rank:ℝ)+2)*((R:ℝ)+1)*((S.rank:ℝ)+1))*(⌈40/tolerance e⌉₊:ℝ) := by rw [divisor_formula]; ring
    _ ≤ (6144*((S.rank:ℝ)+2)*((R:ℝ)+1)*((S.rank:ℝ)+1))*(41/tolerance e) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ ≤ widthFactor S.rank R e := by
      unfold tolerance widthFactor
      have h : (S.rank:ℝ)+1 ≤ (S.rank:ℝ)+2 := by linarith
      have a := mul_le_mul_of_nonneg_left h (by positivity :
        0≤251904*(64*(1+Real.pi))*((S.rank:ℝ)+2)*((R:ℝ)+1))
      field_simp [he.ne']
      nlinarith only [a]

theorem rank_price (S V : Frame n) (R : ℕ) (rank : V.rank≤S.rank+R) :
    (2+(V.rank:ℝ))/(2+(S.rank:ℝ)) ≤ (R:ℝ)+1 := by
  rw [div_le_iff₀ (by positivity)]
  have hd : (V.rank:ℝ)≤(S.rank:ℝ)+R := by exact_mod_cast rank
  nlinarith [mul_nonneg ((Nat.cast_nonneg S.rank : (0:ℝ) ≤ S.rank)) ((Nat.cast_nonneg R : (0:ℝ) ≤ R)), (Nat.cast_nonneg R : (0:ℝ) ≤ R)]

/-- A logarithmic loss, with every parameter referring to the frame returned
by the actual posterior construction. -/
theorem width_price (S V : Frame n) (R : ℕ) {e : ℝ} (he : 0<e) (he1 : e≤1)
    (rank : V.rank≤S.rank+R)
    (rad : V.radius=min (S.radius/(divisor S.rank R (tolerance e):ℝ))
      (newRadius (tolerance e) R)/2) :
    V.logWidth ≤ S.logWidth + Real.log ((R:ℝ)+1) + Real.log (widthFactor S.rank R e) := by
  apply RichPhysical.width_from_ratios
  · rw [Real.exp_log (by positivity)]
    exact rank_price S V R rank
  · rw [Real.exp_log (by unfold widthFactor; positivity)]
    exact radius_price S V R he he1 rad

end R3.WeightedWindow
