import R3.SeedGeometry
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The initial local arithmetic geometry, including the measured same-rank
alternative and the actual many-progressions exit for small source fibers. -/

open Finset
open scoped BigOperators Pointwise
namespace R3.PaidSeedGeometry
open PhysicalChart (Frame State GainOn MinorFrame Many)
open CyclicExtremizer (restrictAt)
open FinePhysicalShell (Fine enlarged narrowCost)
open SeedGeometry (Stage Stack divisor)
open TwoWindowCenter (atCenter)
open RichExtraction (conv mass)

variable {n : ℕ} [NeZero n]

private theorem stage_cost (d : ℕ) : narrowCost d (divisor d) ≤ (2+d)^50 := by
  have k : 32000000000000 ≤ (2+d)^48 :=
    (by norm_num : 32000000000000 ≤ 2^48).trans
      (Nat.pow_le_pow_left (by omega) 48)
  calc
    _ ≤ 32000000000000*((2+d)*(2+d)) := by
      unfold narrowCost divisor FinePhysicalShell.bandSteps FinePhysicalShell.scaleDiv
      nlinarith [Nat.zero_le d]
    _ ≤ (2+d)^48*((2+d)*(2+d)) := Nat.mul_le_mul_right _ k
    _ = (2+d)^50 := by rw [show (50:ℕ)=48+2 from rfl, pow_add, pow_two]

theorem stage_minor {B : Frame n} (V : Stage B) : MinorFrame B V.out 50 := by
  refine ⟨le_rfl,?_⟩
  have pos : 0 < narrowCost B.rank (divisor B.rank) := by
    unfold narrowCost divisor FinePhysicalShell.bandSteps FinePhysicalShell.scaleDiv
    positivity
  change B.radius/(2+B.rank:ℝ)^50 ≤ B.radius/(narrowCost B.rank (divisor B.rank):ℕ)
  apply div_le_div_of_nonneg_left B.radius_pos.le (by exact_mod_cast pos)
  exact_mod_cast stage_cost B.rank

theorem stage_logWidth {B : Frame n} (V : Stage B) :
    V.out.logWidth ≤ B.logWidth+50*Real.log (2+B.rank:ℝ) := by
  have h := (stage_minor V).2
  have d : (0:ℝ)<2+B.rank := by positivity
  have p : B.radius/(2+B.rank:ℝ)^50 > 0 := div_pos B.radius_pos (pow_pos d _)
  have inv := div_le_div_of_nonneg_left d.le p h
  have lg := Real.log_le_log (div_pos d V.out.radius_pos) inv
  change Real.log ((2+B.rank:ℝ)/V.out.radius) ≤ _ at lg
  rw [div_div_eq_mul_div, mul_div_right_comm, Real.log_mul
    (div_pos d B.radius_pos).ne' (pow_pos d _).ne', Real.log_pow] at lg
  exact lg

private theorem chart_log {s : State n} :
    2*Real.log (2+s.frame.rank:ℝ) ≤
       4*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 := by
  have d0 : (0:ℝ) ≤ s.frame.rank := by positivity
  have def0 := s.profile.deficit_nonneg
  have grow : (2+s.frame.rank:ℝ) ≤ 2+s.profile.rank*(2+s.profile.deficit) := by
    change 2+(s.frame.rank:ℝ) ≤ 2+(s.frame.rank:ℝ)*(2+s.profile.deficit)
    nlinarith [mul_nonneg d0 def0]
  have l := Real.log_le_log (by positivity) grow
  have two : (2:ℝ) ≤ 2+s.profile.rank*(2+s.profile.deficit) := by linarith
  have b := Real.log_le_log (by norm_num : (0:ℝ)<2) two
  have t := Real.log_two_gt_d9
  have half : 1/2 ≤ Real.log (2+s.profile.rank*(2+s.profile.deficit)) := by linarith
  nlinarith only [l, mul_nonneg (sub_nonneg.mpr half)
      (show 0≤Real.log (2+s.profile.rank*(2+s.profile.deficit)) by linarith only [half])]

private theorem frame_paid {s : State n} (q : Stack s.frame) :
    q.wide.out.logWidth ≤ s.frame.logWidth+
      200*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 ∧
    q.mid.out.logWidth ≤ s.frame.logWidth+
      200*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2 := by
  have a := stage_logWidth q.wide
  have b := stage_logWidth q.mid
  change q.mid.out.logWidth ≤ q.wide.out.logWidth+50*Real.log (2+s.frame.rank:ℝ) at b
  have z := chart_log (s := s)
  constructor <;> nlinarith only [a,b,z,sq_nonneg (Real.log (2+s.profile.rank*(2+s.profile.deficit)))]

theorem gain_from_center (s : State n) (V : Frame n) (z : ZMod n) {C γ ε : ℝ}
    (hC : 200 ≤ C) (hγ : γ ≤ Real.log (1+1/16384:ℝ))
    (dens : (1+1/16384:ℝ)*s.density ≤ atCenter s.A V.window z)
    (rank : V.rank=s.frame.rank)
    (width : V.logWidth ≤ s.frame.logWidth+
        200*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2) :
    GainOn s V C γ ε := by
  let δ : ZMod n → ℝ := Bohr.uniform ({0}:Finset (ZMod n))
  have point (f : ZMod n → ℝ) (x : ZMod n) : conv f δ x=f x := by
    rw [RichExtraction.conv_comm]
    simp [conv,δ,Bohr.uniform,ite_mul]
  refine ⟨δ,z,1+1/16384,fun x => by simp [δ,Bohr.uniform]; split <;> positivity,
    Bohr.uniform_mass _ (by simp),by norm_num,hγ,?_,?_,?_⟩
  · rw [point,PeakRestriction.peak_eq_count]
    change (1+1/16384:ℝ)*((s.A.card:ℝ)/s.frame.window.card) ≤
      ((restrictAt s.A V.window z).card:ℝ)/V.window.card at dens
    have w : (0:ℝ)<s.frame.window.card := by exact_mod_cast s.frame.window_nonempty.card_pos
    have v : (0:ℝ)<V.window.card := by exact_mod_cast V.window_nonempty.card_pos
    have a : (0:ℝ)<s.A.card := by exact_mod_cast s.live.card_pos
    field_simp [a.ne',v.ne',w.ne'] at dens ⊢
    nlinarith only [dens]
  · rw [rank,sub_self]
    have lb := s.profile.deficit_nonneg
    have hnon := Real.rpow_nonneg (by linarith : 0≤2+s.profile.deficit) (2+3*(ε/20))
    exact mul_nonneg (mul_nonneg (by linarith only [hC]) hnon) (Real.log_nonneg (by norm_num))
  · exact width.trans (add_le_add_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) _)

theorem small_exit {N : ℕ} (s : State (2*N+1)) (q : Stack s.frame) (z : ZMod (2*N+1))
    (dens : (1-1/4096:ℝ)*s.density ≤ atCenter s.A q.wide.out.window z)
    (small : ((restrictAt s.A q.wide.out.window z).card:ℝ)^2 <
        2*((enlarged q.wide.out).card:ℝ)) : Many s 50 := by
  let V := q.wide.out
  let A := restrictAt s.A V.window z
  let W : ℝ := V.window.card
  have w : 0<W := by dsimp only [W]; exact_mod_cast V.window_nonempty.card_pos
  have a := s.density_pos
  have scale : (9/10:ℝ)*s.density*W ≤ A.card := by
    have hv := (le_div_iff₀ w).1 dens
    change (1-1/4096:ℝ)*s.density*W ≤ A.card at hv
    nlinarith only [hv,mul_nonneg a.le w.le]
  have sq := sq_le_sq₀ (by positivity : 0 ≤ (9/10:ℝ)*s.density*W)
    (by positivity : 0 ≤ (A.card:ℝ))
  have sqb := sq.mpr scale
  have enlarge := q.wide_volume
  change ((enlarged V).card:ℝ) ≤ (1+1/100000:ℝ)*W at enlarge
  change (A.card:ℝ)^2 < 2*((enlarged V).card:ℝ) at small
  have key : s.density^2*W ≤ 3 := by
    apply le_of_mul_le_mul_right (a := W) _ w
    nlinarith only [sqb,small,enlarge]
  have incl : W ≤ (s.frame.window.card:ℝ) := by dsimp only [W,V]; exact_mod_cast Finset.card_le_card q.wide.subset
  have original : s.density*(s.frame.window.card:ℝ) = s.A.card :=
    div_mul_cancel₀ _ (by exact_mod_cast s.frame.window_nonempty.card_pos.ne' : (s.frame.window.card:ℝ)≠0)
  have mass := mul_le_mul_of_nonneg_left incl a.le
  rw [original] at mass
  refine ⟨V,V,stage_minor q.wide,stage_minor q.wide,?_⟩
  rw [CyclicExtremizer.count_progressions s.A s.free]
  change s.density^3*W*W ≤ 4*(s.A.card:ℝ)
  calc
    s.density^3*W*W = (s.density^2*W)*(s.density*W) := by ring
    _ ≤ 3*(s.density*W) := mul_le_mul_of_nonneg_right key (mul_nonneg a.le w.le)
    _ ≤ 3*(s.A.card:ℝ) := mul_le_mul_of_nonneg_left mass (by norm_num)
    _ ≤ 4*(s.A.card:ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

structure DenseSeed {N : ℕ} (s : State (2*N+1)) where
  layout : Stack s.frame
  center : ZMod (2*N+1)
  wideDens : (1-1/4096:ℝ)*s.density ≤ atCenter s.A layout.wide.out.window center
  midDens : (1-1/4096:ℝ)*s.density ≤ atCenter s.A layout.mid.out.window center
  large : 2*((enlarged layout.wide.out).card:ℝ) ≤
    ((restrictAt s.A layout.wide.out.window center).card:ℝ)^2

theorem initial_physical_geometry {N : ℕ} (s : State (2*N+1)) (f : Fine s.frame)
    {C γ ε : ℝ} (hC : 200 ≤ C) (hγ : γ ≤ Real.log (1+1/16384:ℝ)) :
    Many s 50 ∨ (∃ V, Fine V ∧ GainOn s V C γ ε) ∨ Nonempty (DenseSeed s) := by
  obtain ⟨q⟩ := SeedGeometry.exists_stack s.frame
  rcases q.select f with ⟨z,_,hw,hm⟩ | ⟨z,_,h⟩ | ⟨z,_,h⟩
  · by_cases large : 2*((enlarged q.wide.out).card:ℝ) ≤
        ((restrictAt s.A q.wide.out.window z).card:ℝ)^2
    · exact Or.inr (Or.inr ⟨⟨q,z,hw,hm,large⟩⟩)
    · exact Or.inl (small_exit s q z hw (lt_of_not_ge large))
  · exact Or.inr (Or.inl ⟨q.wide.out,q.wide.fine_out,
       gain_from_center s _ z hC hγ h rfl (frame_paid q).1⟩)
  · exact Or.inr (Or.inl ⟨q.mid.out,q.mid.fine_out,
       gain_from_center s _ z hC hγ h rfl (frame_paid q).2⟩)

end R3.PaidSeedGeometry
