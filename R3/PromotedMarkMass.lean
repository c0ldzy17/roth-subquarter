import R3.ModerateThreshold
import R3.MomentStateLevels

/-! The finite tangent-order moderate mark supplies a polynomial hit mass
once the input density falls below an explicit positive threshold. -/
namespace R3.PromotedModerate
open PhysicalChart

noncomputable def massThreshold (θ v : ℝ) := Real.exp (-(1/(128*θ))^(2/v))

theorem mass_threshold_pos (θ v : ℝ) : 0<massThreshold θ v := Real.exp_pos _

theorem mass_floor {n : ℕ} [NeZero n] (s : State n) {v θ c a u : ℝ} (vp : 0<v) (θp : 0<θ)
    (cp : 0<c) (ap : 0≤a) (cut : u≤v/(2*c)*Real.log (2+s.profile.deficit))
    (small : s.density<massThreshold θ v) :
    (1/128:ℝ)*(2+s.profile.deficit)^(-v)≤θ*Real.exp (c*(a-u)) := by
  let L := 2+s.profile.deficit
  have lp : 0<L := by dsimp [L]; linarith only [s.profile.deficit_nonneg]
  have lθ : 0<1/(128*θ) := by positivity
  have h:=Real.log_lt_log s.density_pos small
  unfold massThreshold at h
  rw [Real.log_exp] at h
  have lh : (1/(128*θ))^(2/v)≤L := by
    change _≤2+Real.log s.density⁻¹
    rw [Real.log_inv]; linarith only [h]
  have large:=Real.rpow_le_rpow (Real.rpow_nonneg lθ.le _) lh (show 0≤v/2 by linarith)
  rw [←Real.rpow_mul lθ.le,show 2/v*(v/2)=1 by field_simp,Real.rpow_one] at large
  have t : 1/128≤θ*L^(v/2) := by
    have j:=(div_le_iff₀ (mul_pos (by norm_num) θp)).mp large
    nlinarith only [j]
  have neg : L^(-(v/2)) ≤ Real.exp (c*(a-u)) := by
    rw [Real.rpow_def_of_pos lp]
    apply Real.exp_le_exp.mpr
    have cu := mul_le_mul_of_nonneg_left cut cp.le
    change c*u ≤ c*(v/(2*c)*Real.log L) at cu
    have eq : c*(v/(2*c)*Real.log L)=v/2*Real.log L := by field_simp
    rw [eq] at cu
    nlinarith only [cu,mul_nonneg cp.le ap]
  have t':=mul_le_mul_of_nonneg_right t (Real.rpow_nonneg lp.le (-v))
  have eq : θ*L^(v/2)*L^(-v)=θ*L^(-(v/2)) := by
    rw [mul_assoc,←Real.rpow_add lp]; congr 2; ring
  rw [eq] at t'
  exact t'.trans (mul_le_mul_of_nonneg_left neg θp.le)

end R3.PromotedModerate
