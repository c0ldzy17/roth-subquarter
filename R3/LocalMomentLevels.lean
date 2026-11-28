import R3.PromotionSchedule

/-! On every real order greater than one, a probability density with excess
moment has a moderately tall marked set or an actual nonempty high bin.
All heights and masses are retained for the two promotion branches. -/

open scoped BigOperators
open Finset
namespace R3.LocalMomentLevels
variable {X : Type*} [Fintype X]

omit [Fintype X] in
private theorem truncated (h : X → ℝ) (hn : ∀ x,0≤h x) (S : Finset X) {t u : ℝ} (ht : 1<t)
    (hi : ∀ x∈S, h x≤Real.exp u) :
    (∑ x∈S,(h x)^t) ≤ Real.exp ((t-1)*u)*(∑ x∈S,h x) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  by_cases hz : h x=0
  · rw [hz,Real.zero_rpow (by linarith),mul_zero]
  have hp := lt_of_le_of_ne (hn x) (Ne.symm hz)
  have eq : (h x)^t = (h x)^(t-1)*h x := by
    calc
      _ = (h x)^((t-1)+1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add hp,Real.rpow_one]
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (hn x)
  have bound := Real.rpow_le_rpow (hn x) (hi x hx) (show 0≤t-1 by linarith)
  simpa only [←Real.exp_mul,mul_comm u (t-1)] using bound

theorem split (h : X → ℝ) {W t a u K θ : ℝ} (hW : 0<W) (ht : 1<t) (ha : 0<a)
    (hθ : 0<θ) (res : 2*θ*Real.exp ((t-1)*a)+Real.exp ((t-1)*(a/2))≤Real.exp ((t-1)*a))
    (hn : ∀ x,0≤h x) (mass : ∑ x,h x=W) (cap : ∀ x,h x≤Real.exp K)
    (mom : W*Real.exp ((t-1)*a)≤∑ x,(h x)^t) :
    (∃ H : Finset X, H.Nonempty ∧ (∀ x∈H,Real.exp (a/2)≤h x) ∧
      W*θ*Real.exp ((t-1)*(a-u)) ≤ ∑ x∈H,h x) ∨
    ∃ (j : ℕ) (T : Finset X), T.Nonempty ∧ u-1<(j:ℝ) ∧ (j:ℝ)≤K ∧
      (∀ x∈T, Real.exp (j:ℝ)≤h x ∧ h x≤Real.exp ((j:ℝ)+1)) ∧
      (j:ℝ)≤Real.log (W/T.card) ∧
      Real.log (W/T.card)≤t*((j:ℝ)+1)-(t-1)*a+2*Real.log (1+(j:ℝ))-Real.log (θ/2) := by
  classical
  let F := fun x => (h x)^t
  let lo := univ.filter (fun x => h x < Real.exp (a/2))
  let rest := univ.filter (fun x => ¬h x < Real.exp (a/2))
  let H := rest.filter (fun x => h x<Real.exp u)
  let hi := rest.filter (fun x => ¬h x<Real.exp u)
  have lower (x : X) (hx : x∈rest) : Real.exp (a/2)≤h x := le_of_not_gt (mem_filter.mp hx).2
  have cutlo : (∑ x∈lo,F x)≤Real.exp ((t-1)*(a/2))*W := by
    apply (truncated h hn lo ht (fun x hx => (mem_filter.mp hx).2.le)).trans
    exact mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg hn).trans_eq mass) (Real.exp_pos _).le
  have part₁ := sum_filter_add_sum_filter_not univ (fun x => h x<Real.exp (a/2)) F
  have part₂ := sum_filter_add_sum_filter_not rest (fun x => h x<Real.exp u) F
  change (∑ x∈lo,F x)+(∑ x∈rest,F x)=∑ x,F x at part₁
  change (∑ x∈H,F x)+(∑ x∈hi,F x)=∑ x∈rest,F x at part₂
  change W*Real.exp ((t-1)*a)≤∑ x,F x at mom
  by_cases hm : W*θ*Real.exp ((t-1)*a) ≤ ∑ x∈H,F x
  · left
    have hpos := lt_of_lt_of_le (mul_pos (mul_pos hW hθ) (Real.exp_pos _)) hm
    have hH : H.Nonempty := by
      by_contra hh
      simp [not_nonempty_iff_eq_empty.mp hh] at hpos
    refine ⟨H,hH,fun x hx => lower x (mem_filter.mp hx).1,?_⟩
    apply (mul_le_mul_iff_of_pos_left (Real.exp_pos ((t-1)*u))).mp
    have e : Real.exp ((t-1)*u)*(W*θ*Real.exp ((t-1)*(a-u))) =
        W*θ*Real.exp ((t-1)*a) := by
      rw [←mul_assoc,mul_comm (Real.exp _) (W*θ),mul_assoc,←Real.exp_add]
      congr 2
      ring
    rw [e]
    exact hm.trans (truncated h hn H ht (fun x hx => (mem_filter.mp hx).2.le))
  · right
    have high : W*θ*Real.exp ((t-1)*a)≤∑ x∈hi,F x := by
      have fee := mul_le_mul_of_nonneg_left res hW.le
      nlinarith only [fee,cutlo,mom,part₁,part₂,lt_of_not_ge hm]
    let idx := fun x => ⌊Real.log (h x)⌋₊
    let B := fun j : ℕ => hi.filter (fun x => idx x=j)
    let n := ⌊K⌋₊+1
    have hpos (x : X) (hx : x∈hi) : 0<h x := (Real.exp_pos _).trans_le (lower x (mem_filter.mp hx).1)
    have hlg (x : X) (hx : x∈hi) : 0≤Real.log (h x) := by
      apply Real.log_nonneg
      exact (Real.one_le_exp (by linarith : 0≤a/2)).trans (lower x (mem_filter.mp hx).1)
    have irr (x : X) (hx : x∈hi) : idx x∈range n := by
      apply mem_range.mpr
      have lk := (Real.log_le_iff_le_exp (hpos x hx)).mpr (cap x)
      exact Nat.lt_succ_of_le (Nat.floor_mono lk)
    have partition : (∑ j∈range n, ∑ x∈B j,F x) = ∑ x∈hi,F x := sum_fiberwise_of_maps_to irr F
    obtain ⟨j,_,jb⟩ := PromotionSchedule.inverse_square_bin (by dsimp [n]; omega : 0<n)
      (fun j => ∑ x∈B j,F x) (by positivity : 0≤W*θ*Real.exp ((t-1)*a))
      (high.trans_eq partition.symm)
    have jb' : 0<∑ x∈B j,F x := lt_of_lt_of_le (by positivity) jb
    have live : (B j).Nonempty := by
      by_contra empty
      simp [not_nonempty_iff_eq_empty.mp empty] at jb'
    have range_j (x : X) (hx : x∈B j) : (j:ℝ)≤Real.log (h x) ∧
        Real.log (h x)<(j:ℝ)+1 := by
      obtain ⟨xh,jh⟩ := mem_filter.mp hx
      rw [←jh]
      exact ⟨Nat.floor_le (hlg x xh),Nat.lt_floor_add_one _⟩
    have bin (x : X) (hx : x∈B j) : Real.exp (j:ℝ)≤h x ∧ h x≤Real.exp ((j:ℝ)+1) := by
      obtain ⟨lo',hi'⟩ := range_j x hx
      have pos := hpos x (mem_filter.mp hx).1
      exact ⟨(Real.le_log_iff_exp_le pos).mp lo',(Real.log_le_iff_le_exp pos).mp hi'.le⟩
    obtain ⟨y,hy⟩ := live
    have hy' := (mem_filter.mp hy).1
    have lu := (Real.le_log_iff_exp_le (hpos y hy')).mpr (le_of_not_gt (mem_filter.mp hy').2)
    have lk := (Real.log_le_iff_le_exp (hpos y hy')).mpr (cap y)
    have z := range_j y hy
    have jb'' : W*(θ/2)*Real.exp ((t-1)*a)/(1+(j:ℝ))^2 ≤ ∑ x∈B j,(h x)^t := by
      rw [add_comm 1 (j:ℝ)]
      convert jb using 1
      field_simp [show (j:ℝ)+1≠0 by positivity]
    have bounds := PromotionSchedule.bin_log_bounds (B j) ⟨y,hy⟩ h hW (half_pos hθ)
      (Nat.cast_nonneg j) (by linarith : 0≤t) hn mass
      (fun x hx => (bin x hx).1) (fun x hx => (bin x hx).2) jb''
    exact ⟨j,B j,⟨y,hy⟩,by linarith,z.1.trans lk,bin,bounds⟩

end R3.LocalMomentLevels
