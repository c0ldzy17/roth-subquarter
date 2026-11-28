import R3.Bernstein
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Explicit interval padding for one-step shifts of cyclic Fourier polynomials -/

open Finset Complex
open scoped BigOperators
namespace R3.CyclicCutoff

open R3.Bernstein
variable {q : ℕ} [NeZero q]

private theorem phase_integer (n : ℤ) :
    phase (n:ZMod q) 1 = Complex.exp (I * ((2*Real.pi*(n:ℝ)/(q:ℝ):ℝ):ℂ)) := by
  rw [phase, mul_one, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem phase_upper (n : ℤ) : ‖phase (n:ZMod q) 1-1‖ ≤ 2*Real.pi*|(n:ℝ)|/(q:ℝ) := by
  rw [phase_integer]
  calc
    _ ≤ ‖(2*Real.pi*(n:ℝ)/(q:ℝ):ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by simp [Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]

theorem phase_lower (r : ZMod q) :
    4*(r.valMinAbs.natAbs:ℝ)/(q:ℝ) ≤ ‖phase r 1-1‖ := by
  let z := r.valMinAbs
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hz0 : 2*z.natAbs ≤ q := by have h := ZMod.natAbs_valMinAbs_le r; dsimp [z]; omega
  have hz : 2*(z.natAbs:ℝ) ≤ q := by exact_mod_cast hz0
  let θ : ℝ := Real.pi*z/q
  have he : phase r 1 = Complex.exp (I*((2*θ:ℝ):ℂ)) := by
    have h := phase_integer (q:=q) z
    rw [show (z:ZMod q)=r from ZMod.coe_valMinAbs r] at h
    rw [h]
    congr 3
    dsimp [θ]
    ring
  have hab : |θ| = Real.pi*z.natAbs/q := by
    dsimp [θ]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hq]
    simp
  have hθ : |θ| ≤ Real.pi/2 := by
    rw [hab, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have hs := Real.mul_le_sin (abs_nonneg θ) hθ
  have ha : Real.sin |θ| ≤ |Real.sin θ| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h, Real.sin_neg]; exact neg_le_abs _
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hat : 2*θ/2=θ := by ring
  rw [hat, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hscale : 2 / Real.pi * |θ| = 2*z.natAbs/q := by rw [hab]; field_simp
  rw [hscale] at hs
  change 4*(z.natAbs:ℝ)/q ≤ _
  calc
    _ = 2*(2*(z.natAbs:ℝ)/q) := by ring
    _ ≤ _ := by linarith [hs.trans ha]

private def seed (d : ℕ) : Finset (ZMod q) :=
  (range (d+1)).image (fun n : ℕ => (n:ZMod q))

private def envelope (d : ℕ) : Finset (ZMod q) :=
  (Icc (-(d:ℤ)) (2*(d:ℤ))).image (fun n : ℤ => (n:ZMod q))

omit [NeZero q] in
private theorem seed_card (d : ℕ) (hd : d+1 ≤ q) : (seed (q:=q) d).card = d+1 := by
  unfold seed
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : a<q := (mem_range.mp ha).trans_le hd
  have hb' : b<q := (mem_range.mp hb).trans_le hd
  simpa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val hab

omit [NeZero q] in
private theorem envelope_card (d : ℕ) : (envelope (q:=q) d).card ≤ 3*d+1 := by
  unfold envelope
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

/-- If all frequencies have least absolute residue of magnitude at most d,
one step changes the polynomial by at most 16πd/q times its uniform bound. -/
theorem bandwidth (L : Finset (ZMod q)) (a : ZMod q → ℂ) (x : ZMod q) (d : ℕ)
    (hd : d+1 ≤ q) (hband : ∀ r ∈ L, r.valMinAbs.natAbs ≤ d)
    {H : ℝ} (hH : 0 ≤ H) (hbound : ∀ y, ‖synth L a y‖ ≤ H) :
    ‖synth L a (x+1)-synth L a x‖ ≤ 16*Real.pi*d/q*H := by
  classical
  let S := seed (q:=q) d
  let T := envelope (q:=q) d
  let e := 4*Real.pi*d/q
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : S.card=d+1 := seed_card d hd
  have hn : S.Nonempty := card_pos.mp (by omega)
  have hcnt : T.card ≤ 3*d+1 := envelope_card d
  have hp (r : ZMod q) (hr : r∈L) (s : ZMod q) (hz : s∈S) : r+s∈T := by
    obtain ⟨n,hn0,rfl⟩ := mem_image.mp hz
    apply mem_image.mpr
    refine ⟨r.valMinAbs+n, mem_Icc.mpr ?_, ?_⟩
    · have ht := hband r hr
      have hn1 := mem_range.mp hn0
      omega
    · simp [ZMod.coe_valMinAbs]
  have ht (r : ZMod q) (hr:r∈T) : ‖phase r 1-1‖ ≤ e := by
    obtain ⟨n,hn0,rfl⟩ := mem_image.mp hr
    have hn := mem_Icc.mp hn0
    have hnabs : |n| ≤ 2*(d:ℤ) := abs_le.mpr (by omega)
    have hrabs : |(n:ℝ)| ≤ 2*(d:ℝ) := by exact_mod_cast hnabs
    apply (phase_upper n).trans
    dsimp [e]
    apply div_le_div_of_nonneg_right _ hq.le
    nlinarith [mul_le_mul_of_nonneg_left hrabs Real.pi_pos.le]
  have hst (s:ZMod q) (h:s∈S) : s∈T := by
    obtain ⟨n,hn0,rfl⟩ := mem_image.mp h
    have hn1 := mem_range.mp hn0
    exact mem_image.mpr ⟨(n:ℤ), mem_Icc.mpr (by omega), by simp⟩
  have hc : (T.card:ℝ) ≤ (2:ℝ)^2*S.card := by
    rw [hs]; norm_num
    exact_mod_cast (show T.card ≤ 4*(d+1) by omega)
  have h := padded_bernstein S T L a 1 x (by dsimp [e]; positivity) hH
    (by norm_num : (0:ℝ) ≤ 2) hn hp (fun s h => ht s (hst s h)) ht hc hbound
  refine h.trans_eq ?_
  dsimp [e]
  ring

/-- Real, dimension-free Bernstein bound when every spectral phase is close
to one, first for the single step generating the cyclic group. -/
theorem near_one_step (L : Finset (ZMod q)) (a : ZMod q → ℂ) (x : ZMod q)
    {ν H : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hH : 0 ≤ H)
    (ht : ∀ r ∈ L, ‖phase r 1-1‖ ≤ ν) (hbound : ∀ y, ‖synth L a y‖ ≤ H) :
    ‖synth L a (x+1)-synth L a x‖ ≤ 4*Real.pi*ν*H := by
  let d := ⌊(q:ℝ)*ν/4⌋₊
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hdR : (d:ℝ) ≤ (q:ℝ)*ν/4 := Nat.floor_le (by positivity)
  have hd : d+1 ≤ q := by
    have h : (d:ℝ)<(q:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hν1 hq.le]
    have hh : d < q := by exact_mod_cast h
    omega
  have hf (r : ZMod q) (hr:r∈L) : r.valMinAbs.natAbs ≤ d := by
    apply Nat.le_floor
    have h := (div_le_iff₀ hq).mp ((phase_lower r).trans (ht r hr))
    linarith
  refine (bandwidth L a x d hd hf hH hbound).trans (mul_le_mul_of_nonneg_right ?_ hH)
  apply (div_le_iff₀ hq).2
  nlinarith [mul_le_mul_of_nonneg_left hdR Real.pi_pos.le]

/-- Restrict a polynomial to a cyclic orbit, collecting repeated frequencies
on that orbit. This step also covers non-generating translations. -/
theorem orbit_polynomial (L : Finset (ZMod q)) (a : ZMod q → ℂ) (x b j : ZMod q) :
    synth L a (x+b*j) =
      synth (L.image (fun r => r*b))
        (fun s => ∑ r ∈ L with r*b=s, a r * phase r x) j := by
  classical
  unfold synth
  rw [← Finset.sum_fiberwise_of_maps_to (s := L) (t := L.image (fun r => r*b))
    (g := fun r => r*b) (fun r hr => Finset.mem_image_of_mem _ hr)
    (fun r => a r * phase r (x+b*j))]
  apply sum_congr rfl
  intro s _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro r hr
  have hz := (mem_filter.mp hr).2
  rw [phase_arg_add]
  have he : phase r (b*j) = phase s j := by rw [← hz]; simp [phase, mul_assoc]
  rw [he]
  ring

/-- Bernstein bound for *every* shift of a cyclic group, from just the
small-phase hypothesis on the Fourier support and the supremum of the
polynomial. No coefficient-algebra-norm factor is incurred. -/
theorem cyclic_bernstein (L : Finset (ZMod q)) (a : ZMod q → ℂ) (x b : ZMod q)
    {ν H : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hH : 0 ≤ H)
    (ht : ∀ r ∈ L, ‖phase r b-1‖ ≤ ν) (hbound : ∀ y, ‖synth L a y‖ ≤ H) :
    ‖synth L a (x+b)-synth L a x‖ ≤ 4*Real.pi*ν*H := by
  classical
  let V := L.image (fun r => r*b)
  let c := fun s => ∑ r ∈ L with r*b=s, a r*phase r x
  have hV (s : ZMod q) (hs : s ∈ V) : ‖phase s 1-1‖ ≤ ν := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    simpa [phase] using ht r hr
  have hb (y : ZMod q) : ‖synth V c y‖ ≤ H := by
    rw [show synth V c y = synth L a (x+b*y) from (orbit_polynomial L a x b y).symm]
    exact hbound _
  have h := near_one_step V c 0 hν hν1 hH hV hb
  simp only [zero_add] at h
  have h1 : synth V c 1 = synth L a (x+b) := by simpa using (orbit_polynomial L a x b 1).symm
  have h0 : synth V c 0 = synth L a x := by simpa using (orbit_polynomial L a x b 0).symm
  simpa only [h1,h0] using h


end R3.CyclicCutoff
