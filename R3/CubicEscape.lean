import R3.MomentStateLevels

/-! A high cubic moment or a constant-mass mark follows from the initial genuine quadratic seed. -/
open Finset
open scoped BigOperators
namespace R3.CubicEscape
open RealShiftLaw MixedMoment
variable {X : Type*} [Fintype X]

/-- If the part above 33/32 has very small mass, it carries enough of the second
moment to force cubic energy at least log 64. All constants are absolute. -/
theorem dichotomy (p : Law X) {W : ℝ} (hW : 0<W)
    (quadratic : 17/16 ≤ W*∑ z,p.val z^2) :
    (∃ H : Finset X, H.Nonempty ∧ (∀ x∈H, (33/32:ℝ)≤W*p.val x) ∧
      1/4194304 ≤ ∑ x∈H,p.val x) ∨ Real.log 64 ≤ energy W 3 p.val := by
  classical
  let h := fun x => W*p.val x
  let H := univ.filter (fun x => 33/32≤h x)
  let L := univ.filter (fun x => ¬33/32≤h x)
  have low (x : X) (hx : x∈L) : h x≤33/32 := (lt_of_not_ge (mem_filter.mp hx).2).le
  have c1 : ∑ x∈L, p.val x * h x ≤ 33/32 := by
    calc
      _ ≤ ∑ x∈L, p.val x*(33/32) := sum_le_sum fun x hx=>mul_le_mul_of_nonneg_left (low _ hx) (p.nonneg _)
      _ ≤ (∑ x,p.val x)*(33/32) := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg p.nonneg) (by norm_num)
      _ = _ := by rw [p.total,one_mul]
  have global : (∑ x,p.val x*h x) = W*∑ z,p.val z^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro x _; dsimp [h]; ring
  have part := sum_filter_add_sum_filter_not univ (fun x => 33/32≤h x) (fun x => p.val x*h x)
  change (∑ x∈H,p.val x*h x)+(∑ x∈L,p.val x*h x) = _ at part
  have heavy : (1/32:ℝ)≤∑ x∈H,p.val x*h x := by linarith only [quadratic,global,part,c1]
  by_cases mass : 1/4194304≤∑ x∈H,p.val x
  · left
    have ne : H.Nonempty := by
      by_contra bad
      simp [not_nonempty_iff_eq_empty.mp bad] at mass
      norm_num at mass
    exact ⟨H,ne,fun x hx => (mem_filter.mp hx).2,mass⟩
  right
  have cs := Sifting.weighted_square H p.val h p.nonneg
  have pos : 0≤∑ x∈H,p.val x*(h x)^2 := sum_nonneg fun x _=>mul_nonneg (p.nonneg _) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right (le_of_not_ge mass) pos
  have full := sum_le_univ_sum_of_nonneg (s:=H) (fun x => mul_nonneg (p.nonneg x) (sq_nonneg (h x)))
  have sq := pow_le_pow_left₀ (by norm_num : 0≤(1/32:ℝ)) heavy 2
  have third : (4096:ℝ) ≤ ∑ x,p.val x*(h x)^2 := by linarith only [sq,cs,hm,full]
  have norm : (∑ x,p.val x*(h x)^2) = (∑ x,(p.val x)^(3:ℝ))*W^((3:ℝ)-1) := by
    norm_num
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    dsimp [h]
    ring
  rw [norm] at third
  have lg := Real.log_le_log (by norm_num : (0:ℝ)<4096) third
  have logSq : Real.log 4096=2*Real.log 64 := by
    rw [show (4096:ℝ)=64^2 by norm_num, Real.log_pow]; norm_num
  rw [logSq] at lg
  unfold energy
  apply (le_div_iff₀ (by norm_num)).2
  linarith

end R3.CubicEscape
