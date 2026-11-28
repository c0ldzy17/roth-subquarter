import R3.ModerateTrialSelection
import R3.PromotionSchedule

/-! Adaptive selection from physically realized calls. The trial state may
carry the entire smoothing and marking history. Only calls on the actual
reachable trace are required. -/
namespace R3.AdaptiveTrialSelection
open PromotionSchedule

/-- A state-to-state edge retains its physical trial witness. -/
def Step {S T : Type*} (call : S → T → S → Prop) (s u : S) : Prop := ∃ t, call s t u

/-- The affordable trial comes with a trace from the specified start, the
actual window witness, and its measured fee/gain comparison. -/
theorem select_from_calls {S T : Type*} (call : S → T → S → Prop)
    (start : S) (cap : S → ℝ) (fee gain : S → T → S → ℝ) {J : ℕ} {K D : ℝ}
    (hD : 0 ≤ D) (floor : 1 ≤ cap start) (small : cap start < (2:ℝ)^J)
    (next : ∀ j<J, ∀ s, Trace (Step call) j start s →
      ∃ t u, call s t u ∧ fee s t u ≤ D*cap s ∧ cap u ≤ K*gain s t u ∧ 1 ≤ cap u) :
    ∃ j<J, ∃ s t u, Trace (Step call) j start s ∧ call s t u ∧
      fee s t u ≤ (2*K*D)*gain s t u := by
  by_contra! bad
  have recur (j : ℕ) (hj : j ≤ J) :
      ∃ s, Trace (Step call) j start s ∧ 1 ≤ cap s ∧ (2:ℝ)^j * cap s ≤ cap start := by
    induction j with
    | zero => exact ⟨start, .nil _, floor, by simp⟩
    | succ j ih =>
      have h : j < J := by omega
      obtain ⟨s,path,_,past⟩ := ih h.le
      obtain ⟨t,u,selected,price,capNext,lower⟩ := next j h s path
      have excessive := bad j h s t u path selected
      have d : 0 < D := lt_of_le_of_ne hD (by
        rintro rfl
        simp at excessive price
        linarith)
      have cut := mul_le_mul_of_nonneg_left capNext (show 0 ≤ 2*D by positivity)
      have half : 2*cap u < cap s := by
        apply (mul_lt_mul_iff_right₀ d).mp
        nlinarith only [price,excessive,cut]
      refine ⟨u,path.snoc ⟨t,selected⟩,lower,?_⟩
      calc
        (2:ℝ)^(j+1)*cap u = 2^j*(2*cap u) := by rw [pow_succ]; ring
        _ ≤ 2^j*cap s := mul_le_mul_of_nonneg_left half.le (by positivity)
        _ ≤ cap start := past
  obtain ⟨s,_,lo,hi⟩ := recur J le_rfl
  have := mul_le_mul_of_nonneg_left lo (show 0 ≤ (2:ℝ)^J by positivity)
  linarith

/-- Converts a normalized original-source peak with a fixed gain floor into
the multiplicative cap required by geometric selection. -/
theorem cap_of_peak {η γ G Q : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hG : 0 < G) (floor : γ ≤ Real.log (η*G)) (cap : Q ≤ 1+Real.log (2*G)) :
    Q ≤ (1+(1+Real.log (2/η))/γ)*Real.log (η*G) := by
  have x : 0 ≤ Real.log (2/η) := Real.log_nonneg ((le_div_iff₀ hη).2 (by linarith))
  have split : Real.log (2*G) = Real.log (2/η) + Real.log (η*G) := by
    rw [← Real.log_mul (div_pos (by norm_num) hη).ne' (mul_pos hη hG).ne']
    congr 1
    field_simp
  have z : 0 ≤ (1+Real.log (2/η))/γ := by positivity
  have cmp := mul_le_mul_of_nonneg_left floor z
  rw [div_mul_cancel₀ _ hγ.ne'] at cmp
  rw [split] at cap
  linarith

end R3.AdaptiveTrialSelection
