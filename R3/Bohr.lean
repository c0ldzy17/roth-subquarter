import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic

/-! Finite Bohr windows for cyclic-valued characters. A radius is an integer
number of steps in the target cyclic group; widths may differ by coordinate.
The packing bounds below apply to the actual sets, including zero widths. -/

open scoped BigOperators
open Finset
namespace R3.Bohr

variable {G Γ : Type*} [AddCommGroup G] [Fintype G] [Fintype Γ] {N : ℕ}

/-- A signed integer representative of a cyclic phase, of size at most R. -/
def Fits (R : ℕ) (x : ZMod N) : Prop :=
  ∃ z : ℤ, (z : ZMod N) = x ∧ -(R : ℤ) ≤ z ∧ z ≤ R

/-- The ordinary centered Bohr window with specified cyclic phase widths. -/
noncomputable def window (χ : Γ → G →+ ZMod N) (R : Γ → ℕ) : Finset G := by
  classical exact univ.filter fun x => ∀ i, Fits (R i) (χ i x)

@[simp] theorem mem_window {χ : Γ → G →+ ZMod N} {R : Γ → ℕ} {x : G} :
    x ∈ window χ R ↔ ∀ i, Fits (R i) (χ i x) := by
  classical simp [window]

@[simp] theorem zero_mem (χ : Γ → G →+ ZMod N) (R : Γ → ℕ) : 0 ∈ window χ R := by
  apply mem_window.mpr
  intro i
  exact ⟨0, by simp, by simp, by simp⟩

theorem mono (χ : Γ → G →+ ZMod N) {r R : Γ → ℕ} (hr : ∀ i, r i ≤ R i) :
    window χ r ⊆ window χ R := by
  intro x hx
  apply mem_window.mpr
  intro i
  obtain ⟨z, hz, hlo, hhi⟩ := mem_window.mp hx i
  exact ⟨z, hz, by have := hr i; omega, by have := hr i; omega⟩

theorem sub_mem {χ : Γ → G →+ ZMod N} {r R : Γ → ℕ} {x y : G}
    (hx : x ∈ window χ R) (hy : y ∈ window χ r) :
    x-y ∈ window χ (fun i => R i+r i) := by
  apply mem_window.mpr
  intro i
  obtain ⟨u, hu, hu₁, hu₂⟩ := mem_window.mp hx i
  obtain ⟨v, hv, hv₁, hv₂⟩ := mem_window.mp hy i
  exact ⟨u-v, by simp [hu,hv], by omega, by omega⟩

theorem add_mem {χ : Γ → G →+ ZMod N} {r R : Γ → ℕ} {x y : G}
    (hx : x ∈ window χ R) (hy : y ∈ window χ r) :
    x+y ∈ window χ (fun i => R i+r i) := by
  apply mem_window.mpr
  intro i
  obtain ⟨u, hu, hu₁, hu₂⟩ := mem_window.mp hx i
  obtain ⟨v, hv, hv₁, hv₂⟩ := mem_window.mp hy i
  exact ⟨u+v, by simp [hu,hv], by omega, by omega⟩

omit [Fintype G] in
/-- Subtract a representative within each color class. -/
theorem card_le_colors_mul {C : Type*} [Fintype C] (D B : Finset G) (color : G → C)
    (same : ∀ x ∈ D, ∀ y ∈ D, color x = color y → x-y ∈ B) :
    D.card ≤ Fintype.card C * B.card := by
  classical
  have fiber (c : C) : (D.filter (fun x => color x=c)).card ≤ B.card := by
    by_cases h : (D.filter (fun x => color x=c)).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hyD,hyc⟩ := mem_filter.mp hy
      apply card_le_card_of_injOn (fun x => x-y)
      · intro x hx
        obtain ⟨hxD,hxc⟩ := mem_filter.mp hx
        exact same x hxD y hyD (hxc.trans hyc.symm)
      · intro x hx x' hx' heq
        exact sub_left_injective heq
    · simp [not_nonempty_iff_eq_empty.mp h]
  calc
    _ = ∑ c : C, (D.filter (fun x => color x=c)).card :=
      card_eq_sum_card_fiberwise (f := color) (by simp)
    _ ≤ ∑ _ : C, B.card := sum_le_sum fun c _ => fiber c
    _ = _ := by simp

/-- Points in the same width-(r+1) integer bin differ by at most r. -/
private theorem bin_close {a b r : ℕ} (h : a/(r+1)=b/(r+1)) :
    -(r : ℤ) ≤ (a : ℤ)-(b : ℤ) ∧ (a : ℤ)-(b : ℤ) ≤ r := by
  have ha := Nat.mod_add_div a (r+1)
  have hb := Nat.mod_add_div b (r+1)
  have hma := Nat.mod_lt a (show 0 < r+1 by omega)
  have hmb := Nat.mod_lt b (show 0 < r+1 by omega)
  rw [h] at ha
  omega

/-- Exact volume comparison: a large window is covered by at most the
product of the displayed bin counts in translates of the smaller window. -/
theorem local_packing (χ : Γ → G →+ ZMod N) (R r : Γ → ℕ) :
    (window χ R).card ≤ (∏ i, ((2*R i)/(r i+1)+1)) * (window χ r).card := by
  classical
  let lift (x : G) (i : Γ) : ℤ :=
    if h : x ∈ window χ R then (mem_window.mp h i).choose else 0
  have spec (x : G) (hx : x ∈ window χ R) (i : Γ) :
      ((lift x i : ℤ) : ZMod N) = χ i x ∧ -(R i : ℤ) ≤ lift x i ∧ lift x i ≤ R i := by
    simpa only [lift,dite_eq_left hx] using (mem_window.mp hx i).choose_spec
  let pos (x : G) (i : Γ) : ℕ := (lift x i + R i).toNat
  have pos_spec (x : G) (hx : x ∈ window χ R) (i : Γ) :
      (pos x i : ℤ)=lift x i+R i := by
    have hs := (spec x hx i).2.1
    exact Int.toNat_of_nonneg (by omega)
  let Code := (i : Γ) → Fin ((2*R i)/(r i+1)+1)
  let color (x : G) : Code := fun i =>
    if hx : x ∈ window χ R then
      ⟨pos x i/(r i+1), Nat.lt_succ_of_le (Nat.div_le_div_right
        (show pos x i ≤ 2*R i by have := pos_spec x hx i; have := (spec x hx i).2.2; omega))⟩
    else 0
  have h := card_le_colors_mul (window χ R) (window χ r) color (by
    intro x hx y hy heq
    apply mem_window.mpr
    intro i
    have hbin : pos x i/(r i+1)=pos y i/(r i+1) := by
      simpa only [color,dite_eq_left hx,dite_eq_left hy] using congrArg Fin.val (congrFun heq i)
    have hb := bin_close hbin
    have px := pos_spec x hx i
    have py := pos_spec y hy i
    exact ⟨lift x i-lift y i, by simp [(spec x hx i).1,(spec y hy i).1], by omega, by omega⟩)
  simpa [Code, Fintype.card_pi] using h


/-- Every normalized cyclic phase has a representative between zero and N−1. -/
theorem full_window [NeZero N] (χ : Γ → G →+ ZMod N) :
    window χ (fun _ => N-1)=univ := by
  classical
  apply eq_univ_of_forall
  intro x
  apply mem_window.mpr
  intro i
  refine ⟨((χ i x).val : ℤ), by simp, by omega, ?_⟩
  have hv := (χ i x).val_lt
  omega

/-- Global volume with no lower bound on any of the requested widths. -/
theorem global_packing [NeZero N] (χ : Γ → G →+ ZMod N) (r : Γ → ℕ) :
    Fintype.card G ≤ (∏ i, ((2*(N-1))/(r i+1)+1)) * (window χ r).card := by
  simpa only [full_window, card_univ] using local_packing χ (fun _ => N-1) r

/-- A uniform finite doubling constant for arbitrary cyclic Bohr widths. -/
theorem doubling_card (χ : Γ → G →+ ZMod N) (r : Γ → ℕ) :
    (window χ (fun i => 2*r i)).card ≤ 5^(Fintype.card Γ) * (window χ r).card := by
  classical
  refine (local_packing χ (fun i => 2*r i) r).trans (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ ∏ _ : Γ, (5 : ℕ) := by
      refine Finset.prod_le_prod (fun i _ => ?_)
      have h : 2 * (2*r i) / (r i+1) ≤ 4 :=
        Nat.div_le_of_le_mul (by omega)
      omega
    _ = _ := by simp

/-- A finite growth telescope, specialized below to genuine Bohr volumes. -/
private theorem exists_slow_step (v : ℕ → ℝ) {k : ℕ} (hk : 0<k)
    {e : ℝ} (he : 0≤e) (h : v k ≤ (1+e)^k*v 0) :
    ∃ j<k, v (j+1) ≤ (1+e)*v j := by
  by_contra! bad
  have grow : ∀ j, j<k → (1+e)^(j+1)*v 0 < v (j+1) := by
    intro j
    induction j with
    | zero => intro hj; simpa using bad 0 hj
    | succ j ih =>
      intro hj
      calc
        _ = (1+e)*((1+e)^(j+1)*v 0) := by rw [pow_succ]; ring
        _ < (1+e)*v (j+1) := mul_lt_mul_of_pos_left (ih (by omega)) (by linarith)
        _ < _ := bad (j+1) hj
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  subst k
  exact (not_lt_of_ge h) (grow m (Nat.lt_succ_self m))

/-- Choose a centered window whose two neighboring scale changes together
cost at most a prescribed fraction of its lower neighbor. This proves
fixed-resolution regularity from the actual packing estimate. -/
theorem exists_regular_step (χ : Γ → G →+ ZMod N) (u : Γ → ℕ) {k : ℕ} (hk : 0<k)
    {e : ℝ} (he : 0≤e) (budget : (5:ℝ)^(Fintype.card Γ) ≤ (1+e)^k) :
    ∃ j<k, ((window χ (fun i => (2*k+2*j+2)*u i)).card : ℝ) ≤
      (1+e)*(window χ (fun i => (2*k+2*j)*u i)).card := by
  let v (j : ℕ) : ℝ := (window χ (fun i => (2*k+2*j)*u i)).card
  have hs : (fun i => (2*k+2*k)*u i) = (fun i => 2*((2*k)*u i)) := by
    funext i; ring
  have hD := doubling_card χ (fun i => (2*k)*u i)
  have hcast : v k ≤ (5:ℝ)^(Fintype.card Γ)*v 0 := by
    dsimp [v]
    rw [hs]
    exact_mod_cast hD
  obtain ⟨j,hj,hjv⟩ := exists_slow_step v hk he
    (hcast.trans (mul_le_mul_of_nonneg_right budget (by dsimp [v]; positivity)))
  refine ⟨j,hj,?_⟩
  simpa only [v, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hjv



/-- At one point in the first half of a doubling interval, all forward
increments satisfy a single geometric growth bound. -/
private theorem exists_tempered (v : ℕ → ℝ) (hv : Monotone v) (hv₀ : 0<v 0)
    {k : ℕ} {a : ℝ} (ha : 1≤a) (endpt : v (2*k) < a^k*v 0) :
    ∃ j<k, ∀ l≤k, v (j+l) ≤ a^l*v j := by
  classical
  have hap : 0<a := by linarith
  obtain ⟨j,hj,hm⟩ := (range (2*k+1)).exists_max_image
    (fun t => v t / a^t) ⟨0,by simp⟩
  have hjle : j ≤ 2*k := by simpa using hj
  have hzero := hm 0 (by simp)
  simp only [pow_zero, div_one] at hzero
  have start := (le_div_iff₀ (pow_pos hap j)).mp hzero
  have hlt : j<k := by
    by_contra! hh
    have hpower := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hh) hv₀.le
    have := hv hjle
    linarith
  refine ⟨j,hlt,fun l hl => ?_⟩
  have ht := hm (j+l) (mem_range.mpr (by omega))
  have quot := (div_le_div_iff₀ (pow_pos hap _) (pow_pos hap _)).mp ht
  rw [pow_add] at quot
  apply le_of_mul_le_mul_right (a := a^j) (by simpa only [mul_assoc, mul_comm, mul_left_comm] using quot) (pow_pos hap j)

/-- Ordinary Bohr sets have an intermediate scale with simultaneous
upper regularity at every discrete increment through k. -/
theorem exists_regular_band (χ : Γ → G →+ ZMod N) (u : Γ → ℕ) {k : ℕ}
    {a : ℝ} (ha : 1≤a) (budget : (5:ℝ)^(Fintype.card Γ) < a^k) :
    ∃ j<k, ∀ l≤k, ((window χ (fun i => (2*k+j+l)*u i)).card : ℝ) ≤
      a^l*(window χ (fun i => (2*k+j)*u i)).card := by
  let v (j : ℕ) : ℝ := (window χ (fun i => (2*k+j)*u i)).card
  have hm : Monotone v := by
    intro x y hxy
    dsimp [v]
    exact_mod_cast card_le_card (mono χ (r := fun i => (2*k+x)*u i)
      (R := fun i => (2*k+y)*u i)
      (fun i => Nat.mul_le_mul_right _ (Nat.add_le_add_left hxy _)))
  have hp : 0<v 0 := by
    dsimp [v]
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨0,zero_mem χ _⟩
  have e : (fun i => (2*k+2*k)*u i) = (fun i => 2*((2*k)*u i)) := by funext; ring
  have hd : v (2*k) ≤ (5:ℝ)^(Fintype.card Γ)*v 0 := by
    dsimp [v]
    rw [e]
    exact_mod_cast doubling_card χ (fun i => (2*k)*u i)
  obtain ⟨j,hj,hmj⟩ := exists_tempered v hm hp ha
    (hd.trans_lt (mul_lt_mul_of_pos_right budget hp))
  exact ⟨j,hj,fun l hl => by simpa only [v,Nat.add_assoc] using hmj l hl⟩

private theorem sum_complement_le (ψ : AddChar G ℂ) {S C : Finset G} (h : S ⊆ C) :
    ‖(∑ x ∈ C, ψ x) - ∑ x ∈ S, ψ x‖ ≤ (C.card : ℝ) - S.card := by
  classical
  rw [← sum_sdiff_eq_sub h]
  calc
    _ ≤ ∑ x ∈ C \ S, ‖ψ x‖ := norm_sum_le _ _
    _ = _ := by simp [ψ.norm_apply, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

/-- For every Fourier character simultaneously, translation inside an
expanded window controls its variation times the original Fourier mass. -/
theorem translate_annihilation (χ : Γ → G →+ ZMod N) (ψ : AddChar G ℂ)
    (R r : Γ → ℕ) {h : G} (hh : h ∈ window χ r) :
    ‖ψ h-1‖ * ‖∑ x ∈ window χ R, ψ x‖ ≤
      2*(((window χ (fun i => R i+r i)).card : ℝ) - (window χ R).card) := by
  classical
  let S := window χ R
  let C := window χ (fun i => R i+r i)
  let D := S.image fun x => x+h
  have sC : S ⊆ C := mono χ (fun _ => Nat.le_add_right ..)
  have dC : D ⊆ C := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact add_mem hx hh
  have size : D.card=S.card := card_image_of_injective _ (fun x y he => add_right_cancel he)
  have trans : (∑ x ∈ D, ψ x) = (∑ x ∈ S, ψ x)*ψ h := by
    dsimp only [D]
    rw [sum_image (fun x _ y _ he => add_right_cancel he),sum_mul]
    exact sum_congr rfl (fun x _ => ψ.map_add_eq_mul x h)
  have algebra : ((ψ h-1)*(∑ x ∈ S,ψ x)) =
       ((∑ x ∈ C,ψ x)-(∑ x ∈ S,ψ x)) -
       ((∑ x ∈ C,ψ x)-(∑ x ∈ D,ψ x)) := by rw [trans]; ring
  change ‖ψ h-1‖*‖∑ x ∈ S,ψ x‖ ≤ 2*((C.card : ℝ)-S.card)
  rw [← norm_mul,algebra]
  refine (norm_sub_le _ _).trans ?_
  have hS := sum_complement_le ψ sC
  have hD := sum_complement_le ψ dC
  rw [size] at hD
  linarith



/-- A concrete local half-spectrum annihilation theorem. One choice of scale
works for every band offset, every shift there, and every large character.
The threshold uses the unnormalized character sum on the selected window. -/
theorem regular_band_half_spectrum (χ : Γ → G →+ ZMod N) (u : Γ → ℕ) {k : ℕ}
    {a : ℝ} (ha : 1≤a) (budget : (5:ℝ)^(Fintype.card Γ) < a^k) :
    ∃ j<k, ∀ l≤k, ∀ h ∈ window χ (fun i => l*u i), ∀ ψ : AddChar G ℂ,
      ((window χ (fun i => (2*k+j)*u i)).card : ℝ) ≤
        2*‖∑ x ∈ window χ (fun i => (2*k+j)*u i), ψ x‖ →
      ‖ψ h-1‖ ≤ 4*(a^l-1) := by
  obtain ⟨j,hj,band⟩ := exists_regular_band χ u ha budget
  refine ⟨j,hj,fun l hl h hh ψ large => ?_⟩
  let R (i : Γ) := (2*k+j)*u i
  let S := window χ R
  have hp : 0 < (S.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨0,zero_mem χ R⟩)
  have eqR : (fun i => R i+l*u i)=(fun i => (2*k+j+l)*u i) := by
    funext i; dsimp [R]; ring
  have movement := translate_annihilation χ ψ R (fun i => l*u i) hh
  rw [eqR] at movement
  have hsize := band l hl
  change (S.card : ℝ) ≤ 2*‖∑ x ∈ S, ψ x‖ at large
  change ‖ψ h-1‖ * ‖∑ x ∈ S, ψ x‖ ≤
    2*(((window χ (fun i => (2*k+j+l)*u i)).card : ℝ) - S.card) at movement
  change ((window χ (fun i => (2*k+j+l)*u i)).card : ℝ) ≤ a^l*S.card at hsize
  apply le_of_mul_le_mul_right (a := (S.card : ℝ)) _ hp
  nlinarith only [mul_le_mul_of_nonneg_left large (norm_nonneg (ψ h-1)),movement,hsize]

/-- An explicit sampling budget for the preceding geometric-scale theorem. -/
theorem regular_budget {e : ℝ} (he : 0≤e) {m : ℕ} (hm : 5≤(m:ℝ)*e) (d : ℕ) :
    (5:ℝ)^d < (1+e)^(m*(d+1)) := by
  have b := one_add_mul_le_pow (show -2 ≤ e by linarith) m
  have h6 : (6:ℝ) ≤ (1+e)^m := by linarith
  have p : (6:ℝ)^(d+1) ≤ ((1+e)^m)^(d+1) := pow_le_pow_left₀ (by norm_num) h6 _
  have p5 : (5:ℝ)^d ≤ 6^d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_mul]
  refine lt_of_lt_of_le ?_ p
  rw [pow_succ]
  have z : (0:ℝ) < 6^d := by positivity
  linarith

end R3.Bohr
