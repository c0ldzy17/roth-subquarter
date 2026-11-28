import R3.PhysicalChart
import R3.BohrSmoothing
import R3.RichExtraction

/-! An analytic convolution peak is the relative density gain of one actual,
nonempty, progression-free restriction on the specified Bohr window. -/

open Finset
open scoped BigOperators
namespace R3.PeakRestriction
open PhysicalChart RichExtraction

section Fiber
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem uniform_reflected_peak (A V : Finset G) (t : G) :
    conv (reflect (Bohr.uniform V)) (Bohr.uniform A) t =
      ((CyclicExtremizer.restrictAt A V t).card : ℝ) * ((V.card:ℝ)⁻¹ * (A.card:ℝ)⁻¹) := by
  classical
  unfold conv
  rw [← Equiv.sum_comp (Equiv.neg G) (fun x => reflect (Bohr.uniform V) x * Bohr.uniform A (t-x))]
  calc
    _ = ∑ x : G, if x ∈ CyclicExtremizer.restrictAt A V t then
          (V.card:ℝ)⁻¹ * (A.card:ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ V <;> by_cases ha : t+x ∈ A <;>
        simp [reflect, Bohr.uniform, CyclicExtremizer.restrictAt, hx, ha]
    _ = _ := by simp

end Fiber
variable {n : ℕ} [NeZero n]

theorem Frame.neg_mem {B : Frame n} {x : ZMod n} (hx : x ∈ B.window) :
    -x ∈ B.window := by
  have zero := Bohr.zero_mem B.freq (fun _ => 0)
  simpa [Frame.window] using Bohr.sub_mem zero hx

theorem Frame.reflect_uniform (B : Frame n) :
    reflect (Bohr.uniform B.window) = Bohr.uniform B.window := by
  funext x
  have iff : -x ∈ B.window ↔ x ∈ B.window :=
    ⟨fun h => by simpa using Frame.neg_mem h, Frame.neg_mem⟩
  simp [reflect, Bohr.uniform, iff]

theorem peak_eq_count (s : State n) (B : Frame n) (t : ZMod n) :
    conv (Bohr.uniform s.A) (Bohr.uniform B.window) t =
        ((CyclicExtremizer.restrictAt s.A B.window t).card : ℝ) *
          ((B.window.card:ℝ)⁻¹ * (s.A.card:ℝ)⁻¹) := by
  rw [conv_comm]
  simpa [Frame.reflect_uniform] using uniform_reflected_peak s.A B.window t

/-- Even if the observed peak comes after a further probability convolution,
it yields a genuine recentered subset on precisely the chosen Bohr window. -/
theorem step_of_smoothed_peak (s : State n) (B : Frame n) (p : ZMod n → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : mass p = 1) {g : ℝ} (hg : 0 < g) (z : ZMod n)
    (hit : g ≤ (s.frame.window.card:ℝ)*conv (conv (Bohr.uniform s.A) (Bohr.uniform B.window)) p z) :
    ∃ (t : ZMod n) (live : (CyclicExtremizer.restrictAt s.A B.window t).Nonempty),
      Real.log g ≤ s.profile.deficit - (s.next B t live).profile.deficit := by
  classical
  let f := conv (Bohr.uniform s.A) (Bohr.uniform B.window)
  obtain ⟨t,_,hmax⟩ := exists_max_image (univ : Finset (ZMod n)) f univ_nonempty
  have bound : conv f p z ≤ f t := by
    simpa [hm] using cap_conv f p (f t) (fun x => hmax x (mem_univ x)) hp hm z
  have hit' : g ≤ (s.frame.window.card:ℝ)*f t :=
    hit.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  dsimp only [f] at hit'
  rw [peak_eq_count] at hit'
  have ha : (0:ℝ)<s.A.card := by exact_mod_cast s.live.card_pos
  have hb : (0:ℝ)<B.window.card := by exact_mod_cast B.window_nonempty.card_pos
  have cnt : g*((s.A.card:ℝ)*B.window.card) ≤
      ((CyclicExtremizer.restrictAt s.A B.window t).card:ℝ)*s.frame.window.card := by
    field_simp [ha.ne', hb.ne'] at hit'
    nlinarith only [hit']
  have live : (CyclicExtremizer.restrictAt s.A B.window t).Nonempty := by
    apply card_pos.mp
    by_contra! zc
    have zz : (CyclicExtremizer.restrictAt s.A B.window t).card=0 := by omega
    rw [zz, Nat.cast_zero, zero_mul] at cnt
    exact (not_lt_of_ge cnt) (mul_pos hg (mul_pos ha hb))
  exact ⟨t,live, State.log_gain (t := s.next B t live) hg cnt⟩

end R3.PeakRestriction
