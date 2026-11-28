import R3.ReachableArithmetic

namespace R3.ReachableArithmetic

open PromotionSchedule (Trace Payment LocalBounds)

/-- The manuscript's local parameter uses the density of the present chart. -/
structure LocalCharge (p q : Profile) (C γ ε : ℝ) : Prop where
  gain_floor : γ ≤ p.deficit - q.deficit
  rank_payment : Payment (2 + p.deficit) (ε / 20) C
    (q.rank - p.rank) (p.deficit - q.deficit)
  radius_step : q.logRadius ≤ p.logRadius +
    C * Real.log (2 + p.rank * (2 + p.deficit)) ^ 2

noncomputable def scaleConstant (C ε : ℝ) : ℝ :=
  8 * C * (2 : ℝ) ^ (2 + 3 * (ε / 20))

private theorem scaleConstant_four {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    4 * C ≤ scaleConstant C ε := by
  have hpow : 1 ≤ (2 : ℝ) ^ (2 + 3 * (ε / 20)) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  unfold scaleConstant
  nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 8*C)]

theorem localCharge_to_charge {p q : Profile} {L C γ ε : ℝ}
    (hL : 2 ≤ L) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hdef : p.deficit ≤ L) (h : LocalCharge p q C γ ε) :
    Charge p q L (scaleConstant C ε) γ ε := by
  let ℓ := 2 + p.deficit
  have hl : 0 < ℓ := by dsimp [ℓ]; linarith [p.deficit_nonneg]
  have hlL : ℓ ≤ 2*L := by dsimp [ℓ]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hgain : 0 ≤ p.deficit - q.deficit := hγ.trans h.gain_floor
  have exp0 : 0 ≤ 2 + 3*(ε/20) := by linarith
  have powLe : ℓ^(2+3*(ε/20)) ≤ (2:ℝ)^(2+3*(ε/20)) * L^(2+3*(ε/20)) := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hL0]
    exact Real.rpow_le_rpow hl.le hlL exp0
  have price := PromotionSchedule.payment_rank hl hC hgain h.rank_payment
  have hscale := scaleConstant_four hC hε
  refine ⟨h.gain_floor, ⟨L, by linarith, le_rfl, Or.inl ?_⟩, ?_⟩
  · calc
      q.rank-p.rank ≤ 2*C * ℓ^(2+3*(ε/20)) * (p.deficit-q.deficit) := price
      _ ≤ 2*C * ((2:ℝ)^(2+3*(ε/20)) * L^(2+3*(ε/20))) * (p.deficit-q.deficit) := by
        gcongr
      _ ≤ scaleConstant C ε * L^(2+3*(ε/20)) * (p.deficit-q.deficit) := by
        unfold scaleConstant
        have hfac : 0 ≤ (2:ℝ)^(2+3*(ε/20))*L^(2+3*(ε/20))*(p.deficit-q.deficit) := by positivity
        nlinarith only [mul_nonneg hC hfac]
  · have arg : 0 ≤ p.rank * L := mul_nonneg p.rank_nonneg hL0
    have hb : 2+p.rank*ℓ ≤ (2+p.rank*L)^2 := by
      have := mul_le_mul_of_nonneg_left hlL p.rank_nonneg
      nlinarith only [this, arg, sq_nonneg (p.rank*L)]
    have lpos : 0 ≤ Real.log (2+p.rank*ℓ) :=
      Real.log_nonneg (by linarith [mul_nonneg p.rank_nonneg hl.le])
    have logLe := Real.log_le_log (by linarith [mul_nonneg p.rank_nonneg hl.le] :
        0 < 2+p.rank*ℓ) hb
    rw [Real.log_pow] at logLe
    have sqLe := pow_le_pow_left₀ lpos logLe 2
    calc
      q.logRadius ≤ p.logRadius + C * Real.log (2+p.rank*ℓ)^2 := h.radius_step
      _ ≤ p.logRadius + C * ((2:ℕ)*Real.log (2+p.rank*L))^2 := by gcongr
      _ ≤ p.logRadius + scaleConstant C ε * Real.log (2+p.rank*L)^2 := by
        convert add_le_add_right (mul_le_mul_of_nonneg_right hscale (sq_nonneg (Real.log (2+p.rank*L)))) p.logRadius using 1 <;> push_cast <;> ring

/-- Converting physically reachable local charges to a global run automatically
bounds every local scale by twice the extremal reference scale. -/
theorem finite_run_from_local {S : Type*} (p : S → Profile) (step : S → S → Prop)
    (start : S) {L C γ ε logN : ℝ} (hL : 2 ≤ L) (hC : 1 ≤ C) (hγ : 0 < γ)
    (hε : 0 ≤ ε) (hd : (p start).deficit ≤ L)
    (hr : (p start).rank ≤ C) (hw : 1+(p start).logRadius ≤ C)
    (charge : ∀ {x y}, step x y → LocalCharge (p x) (p y) C γ ε)
    (advance : ∀ {k x}, Trace step k start x →
      Terminal (p x) L C logN ∨ ∃ y, step x y) :
    ∃ n : ℕ, ∃ r : Iteration.Run n, LocalBounds r L (scaleConstant C ε) γ ε logN := by
  let good (x y : S) := step x y ∧ (p x).deficit ≤ L
  have erase {k : ℕ} {x y : S} (a : Trace good k x y) : Trace step k x y := by
    induction a with
    | nil => exact .nil _
    | snoc _ edge ih => exact ih.snoc edge.1
  have cap {k : ℕ} {x : S} (a : Trace good k start x) : (p x).deficit ≤ L := by
    induction a with
    | nil => exact hd
    | snoc _ edge _ =>
      have f := (charge edge.1).gain_floor
      linarith [edge.2]
  have hscale : C ≤ scaleConstant C ε := by
    linarith [scaleConstant_four (by linarith : 0 ≤ C) hε]
  apply finite_run p good start hγ hd (hr.trans hscale) (hw.trans hscale)
  · intro x y edge
    exact localCharge_to_charge hL (by linarith) hγ.le hε edge.2 (charge edge.1)
  · intro k x a
    rcases advance (erase a) with terminal | ⟨y, edge⟩
    · apply Or.inl
      exact terminal.trans (add_le_add (mul_le_mul_of_nonneg_right hscale (by linarith))
        (mul_le_mul_of_nonneg_right hscale (mul_nonneg (p x).rank_nonneg (p x).width_nonneg)))
    · exact Or.inr ⟨y, edge, cap a⟩

end R3.ReachableArithmetic
