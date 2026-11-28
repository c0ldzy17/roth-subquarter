import R3.ProtectedGain
import R3.RecenteredPeak

/-! Physical one-sided shells with two simultaneous volume tolerances.
All scale divisors are explicit, and integer rounding is part of the radius
certificate, including when a coordinate width vanishes. -/

open Finset
open scoped BigOperators Pointwise
namespace R3.FinePhysicalShell
open PhysicalChart (Frame State)

def scaleDiv (d : ℕ) : ℕ := 2000000*(d+2)
def bandSteps (d : ℕ) : ℕ := 500000*(d+1)
def narrowCost (d D : ℕ) : ℕ := 4*bandSteps d*D

variable {n : ℕ} [NeZero n]

noncomputable def enlarged (B : Frame n) : Finset (ZMod n) :=
  Bohr.window B.freq (fun i => B.width i + B.width i / scaleDiv B.rank)

def Fine (B : Frame n) : Prop :=
  (enlarged B).card ≤ (1+1/100000:ℝ)*B.window.card ∧ DensePhysical.Protected B

theorem full_fine : Fine (PhysicalChart.fullFrame n) := by
  refine ⟨?_, DensePhysical.full_protected⟩
  rw [PhysicalChart.full_window]
  have h := Finset.card_le_univ (enlarged (PhysicalChart.fullFrame n))
  have h' : ((enlarged (PhysicalChart.fullFrame n)).card:ℝ) ≤ (Finset.univ : Finset (ZMod n)).card := by exact_mod_cast h
  linarith [(Nat.cast_nonneg (Finset.univ : Finset (ZMod n)).card : (0:ℝ) ≤ _)]

private theorem small_power {t : ℝ} {m : ℕ} (ht : 0 ≤ t) (h1 : t ≤ 1)
    (hm : (m:ℝ)*t ≤ 1/2) : (1+t)^m ≤ 2 := by
  have low := one_add_mul_le_pow (a := -t) (by linarith) m
  have hl : 1/2 ≤ (1-t)^m := by
    rw [sub_eq_add_neg]
    linarith only [low,hm]
  have high : ((1+t)*(1-t))^m ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg t])
  rw [mul_pow] at high
  have use := mul_le_mul_of_nonneg_left hl (show 0 ≤ (1+t)^m by positivity)
  calc
    (1+t)^m = ((1+t)^m*(1/2))*2 := by rw [mul_assoc]; norm_num
    _ ≤ ((1+t)^m*(1-t)^m)*2 := mul_le_mul_of_nonneg_right use (by norm_num)
    _ ≤ 1*2 := mul_le_mul_of_nonneg_right high (by norm_num)
    _ = 2 := one_mul _

private theorem coarse_factor : (1+1/100000:ℝ)^1500 ≤ 2 :=
  small_power (by norm_num) (by norm_num) (by norm_num)

/-- A narrowed frame with the same frequency list as its parent.
The resulting widths are carried explicitly for geometric transports. -/
structure Layer (B : Frame n) (D : ℕ) where
  w : Fin B.rank → ℕ
  bound : ∀ i, D*w i ≤ B.width i
  fits : ∀ i, B.radius/(narrowCost B.rank D:ℕ)*n ≤ (w i:ℝ)+1
  fine : ((Bohr.window B.freq (fun i => w i+w i/scaleDiv B.rank)).card:ℝ) ≤
      (1+1/100000:ℝ)*(Bohr.window B.freq w).card
  coarse : (Bohr.window B.freq (fun i => w i+w i/(1024*(B.rank+2)))).card ≤
      2*(Bohr.window B.freq w).card

noncomputable def Layer.frame {B : Frame n} {D : ℕ} (U : Layer B D) (hD : 0<D) : Frame n where
  rank := B.rank
  freq := B.freq
  width := U.w
  radius := B.radius/(narrowCost B.rank D:ℕ)
  radius_pos := div_pos B.radius_pos (by unfold narrowCost bandSteps; positivity)
  radius_le := by
    apply (div_le_one (by unfold narrowCost bandSteps; positivity : (0:ℝ)<(narrowCost B.rank D:ℕ))).2
    exact B.radius_le.trans (by exact_mod_cast (by unfold narrowCost bandSteps; positivity : 0<narrowCost B.rank D))
  fits := U.fits

theorem Layer.frame_fine {B : Frame n} {D : ℕ} (U : Layer B D) (hD : 0<D) :
    Fine (U.frame hD) := ⟨U.fine,U.coarse⟩

theorem exists_layer (B : Frame n) (D : ℕ) (hD : 0<D) : Nonempty (Layer B D) := by
  let k := bandSteps B.rank
  let H := narrowCost B.rank D
  let u (i : Fin B.rank) := B.width i / H
  have hk : 0<k := by dsimp [k,bandSteps]; positivity
  have hH : 0<H := by dsimp [H,narrowCost,bandSteps]; positivity
  obtain ⟨j,hj,band⟩ := Bohr.exists_regular_band B.freq u (k := k) (a := 1+(1/100000:ℝ))
    (by norm_num) (by simpa [k,bandSteps] using
      Bohr.regular_budget (e := (1/100000:ℝ)) (by norm_num) (m := 500000) (by norm_num) B.rank)
  let w (i : Fin B.rank) := (2*k+j)*u i
  have mulFit (i : Fin B.rank) : H*u i ≤ B.width i := by
    simpa [u,Nat.mul_comm] using Nat.div_mul_le_self (B.width i) H
  have small (i : Fin B.rank) : D*w i ≤ B.width i := by
    dsimp only [w]
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show D*(2*k+j) ≤ H by
      change D*(2*k+j) ≤ 4*k*D
      have h2 : 2*k+j ≤ 4*k := by omega
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left D h2)).trans (mulFit i)
  refine ⟨⟨w,small,?_,?_,?_⟩⟩
  · intro i
    have hu : u i ≤ w i := Nat.le_mul_of_pos_left _ (by omega : 0<2*k+j)
    have modb := Nat.mod_lt (B.width i) hH
    have eqn := Nat.mod_add_div (B.width i) H
    have hr : B.width i+1 ≤ H*(u i+1) := by
      dsimp only [u]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have total := hr.trans (Nat.mul_le_mul_left H (Nat.add_le_add_right hu 1))
    have total' : (B.width i:ℝ)+1 ≤ (H:ℝ)*((w i:ℝ)+1) := by exact_mod_cast total
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by exact_mod_cast hH : (0:ℝ)<H)).mpr
    simpa only [mul_comm (H:ℝ)] using (B.fits i).trans total'
  · have h := band 1 (by omega)
    rw [pow_one] at h
    apply le_trans _ h
    exact_mod_cast Finset.card_le_card (Bohr.mono B.freq (fun i => by
      have scale : 2*k+j ≤ scaleDiv B.rank := by
        dsimp only [k,bandSteps,scaleDiv] at hj ⊢
        omega
      have hd : w i/scaleDiv B.rank ≤ u i := Nat.div_le_of_le_mul (by
        simpa only [w,Nat.mul_comm (u i)] using Nat.mul_le_mul_right (u i) scale)
      change w i+_ ≤ (2*k+j+1)*u i
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add_left hd _))
  · have h := band 1500 (by dsimp [k,bandSteps]; omega)
    have scale : 2*k+j ≤ 1500*(1024*(B.rank+2)) := by
      dsimp only [k,bandSteps] at hj ⊢
      omega
    have incl := Finset.card_le_card (Bohr.mono B.freq (r := fun i => w i+w i/(1024*(B.rank+2)))
      (R := fun i => (2*k+j+1500)*u i) (fun i => by
        have hd : w i/(1024*(B.rank+2)) ≤ 1500*u i := Nat.div_le_of_le_mul (by
          simpa only [w,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
            Nat.mul_le_mul_right (u i) scale)
        rw [Nat.add_mul]
        exact Nat.add_le_add_left hd _))
    have res := h.trans (mul_le_mul_of_nonneg_right coarse_factor (Nat.cast_nonneg _))
    exact incl.trans (by exact_mod_cast res)

end R3.FinePhysicalShell
