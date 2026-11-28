import R3.FineSeedIteration
import R3.SparseIteration

/-! Reducing the literal subquarter implication to the analytic continuation
of an actual large, dense, common-centered seed. The fine-shell property
is preserved along the physical trace itself. -/

open Filter
namespace R3.PositiveSeedIteration
open PhysicalChart (State Frame Transition Many GainOn)
open ReachableArithmetic (Terminal LocalCharge scaleConstant finite_run_from_local)
open FinePhysicalShell (Fine)
open PaidSeedGeometry (DenseSeed)

def FineStep {n : ℕ} [NeZero n] (C γ ε : ℝ) (s t : State n) : Prop :=
  Transition C γ ε s t ∧ Fine t.frame

theorem rank_zero_window {n : ℕ} [NeZero n] (B : Frame n) (hz : B.rank=0) :
    B.window=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  apply Bohr.mem_window.mpr
  intro i
  have hi:=i.isLt
  omega

theorem positive_rank_of_transition {n : ℕ} [NeZero n] {s t : State n}
    {C γ ε : ℝ} (hγ : 0<γ) (step : Transition C γ ε s t) : 0<t.frame.rank := by
  rcases step with ⟨⟨B,a,live,rfl⟩,paid⟩
  by_contra! hz
  change B.rank≤0 at hz
  have full := rank_zero_window B (by omega)
  let A := CyclicExtremizer.restrictAt s.A B.window a
  have sub : A.image (fun x => a+x) ⊆ s.A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (add_right_injective a)] at card
  have dense : (s.next B a live).density ≤ s.density := by
    change (A.card:ℝ)/B.window.card ≤ (s.A.card:ℝ)/s.frame.window.card
    apply div_le_div₀ (by positivity) (by exact_mod_cast card)
      (by exact_mod_cast s.frame.window_nonempty.card_pos)
    rw [full]
    exact_mod_cast Finset.card_le_univ s.frame.window
  have quot := (div_le_one s.density_pos).2 dense
  have lg := Real.log_nonpos (div_nonneg (s.next B a live).density_pos.le s.density_pos.le) quot
  rw [←State.profile_drop] at lg
  linarith only [hγ,paid.gain_floor,lg]

/-- All physical geometry and both simple exits are supplied separately.
The remaining continuation starts only after a large seed exists. -/
def SeedContinuation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, 0 < α ∧ ∃ C γ : ℝ,
    200 ≤ C ∧ 0 < γ ∧ γ ≤ Real.log (1+1/16384:ℝ) ∧
    ∀ᶠ N : ℕ in atTop, ∀ (s : State (2*N+1)), Fine s.frame → 0<s.frame.rank → s.density < α →
      DenseSeed s → Many s 50 ∨ ∃ B, Fine B ∧ GainOn s B C γ ε

private theorem enlarge {p q : ReachableArithmetic.Profile} {C C' γ ε : ℝ} (hC : 0 ≤ C)
    (hC' : 2*C ≤ C') (hγ : 0 ≤ γ) (h : LocalCharge p q C γ ε) : LocalCharge p q C' γ ε := by
  have hg := hγ.trans h.gain_floor
  have hl : 0 < 2+p.deficit := by linarith [p.deficit_nonneg]
  have paid := PromotionSchedule.payment_rank hl hC hg h.rank_payment
  refine ⟨h.gain_floor, Or.inl (paid.trans ?_), h.radius_step.trans ?_⟩
  · gcongr
  · have cc : C ≤ C' := by linarith
    gcongr

theorem promotionRuns_of_seed (arithmetic : SeedContinuation) : PromotionSchedule.PromotionRuns := by
  intro ε hε
  obtain ⟨α, hα, C, γ, hC, hγ, maxγ, ev⟩ := arithmetic ε hε
  obtain ⟨D, hD, dense⟩ := DensePhysical.uniform_terminal hα
  let P := max (2*C) D
  have hC0 : 0 ≤ C := by linarith
  have hPC : 2*C ≤ P := le_max_left _ _
  have hPD : D ≤ P := le_max_right _ _
  have hP : 1 ≤ P := hD.trans hPD
  have hp1 : (1:ℝ) ≤ 2^(2+3*(ε/20)) := Real.one_le_rpow (by norm_num) (by linarith)
  have hpScale : 1 ≤ scaleConstant P ε := by
    unfold scaleConstant
    nlinarith [mul_le_mul_of_nonneg_left hp1 (by linarith : 0≤8*P)]
  refine ⟨scaleConstant P ε, hpScale, γ, hγ, ?_⟩
  filter_upwards [ev, eventually_ge_atTop 1] with N localExit hN
  obtain ⟨start, hfull, hcard, hdef, hr, hw⟩ := PhysicalChart.exists_full_start N hN
  let L := 2 + R3.deficit N
  have hL : 2 ≤ L := by dsimp [L]; linarith [R3.deficit_nonneg hN]
  apply finite_run_from_local State.profile (FineStep C γ ε) start hL hP hγ hε.le
    hdef (hr.trans_le hP) (hw.trans (by linarith))
  · intro x y edge
    exact enlarge hC0 hPC hγ.le edge.1.2
  · intro j s path
    have erase {j : ℕ} {x y : State (2*N+1)}
        (p : PromotionSchedule.Trace (FineStep C γ ε) j x y) :
        PromotionSchedule.Trace (Transition C γ ε) j x y := by
      induction p with
      | nil => exact .nil _
      | snoc _ edge ih => exact ih.snoc edge.1
    have viable {j : ℕ} {x y : State (2*N+1)} (base : Fine x.frame)
        (p : PromotionSchedule.Trace (FineStep C γ ε) j x y) : Fine y.frame := by
      cases p with
      | nil => exact base
      | snoc _ edge => exact edge.2
    have base : Fine start.frame := hfull ▸ FinePhysicalShell.full_fine
    have localFine := viable base path
    have rankPos : 0<s.frame.rank := by
      cases path with
      | nil => rw [hfull]; exact Nat.zero_lt_one
      | snoc _ edge => exact positive_rank_of_transition hγ edge.1
    by_cases sparse : s.density < α
    · have combined : Many s 50 ∨ ∃ V, Fine V ∧ GainOn s V C γ ε := by
        rcases PaidSeedGeometry.initial_physical_geometry s localFine hC maxγ with m | g | ⟨seed⟩
        · exact Or.inl m
        · exact Or.inr g
        · exact localExit s localFine rankPos sparse seed.some
      rcases combined with stop | ⟨B, hB, gain⟩
      · exact Or.inl (PhysicalChart.terminal_of_many hN s (by linarith)
          ((PhysicalChart.deficit_le_of_trace hγ.le (erase path)).trans hdef) (by norm_num <;> linarith) (by norm_num <;> linarith) stop)
      · obtain ⟨t, ht, edge⟩ := PhysicalChart.transition_on s B hC0 gain
        exact Or.inr ⟨t, edge, ht.symm ▸ hB⟩
    · apply Or.inl
      have bound := dense (2*N+1) s L (by linarith) (le_of_not_gt sparse) localFine.2
      have nc : Real.log (N:ℝ) ≤ Real.log (2*N+1 : ℕ) :=
        Real.log_le_log (by exact_mod_cast hN : (0:ℝ)<N) (by exact_mod_cast (by omega : N ≤ 2*N+1))
      exact nc.trans (bound.trans (add_le_add (mul_le_mul_of_nonneg_right hPD (by linarith))
        (mul_le_mul_of_nonneg_right hPD (mul_nonneg s.profile.rank_nonneg s.profile.width_nonneg))))


theorem allSubquarter_of_seedContinuation (h : SeedContinuation) : Statements.AllSubquarterBounds :=
  Statements.allSubquarter_of_arithmeticRuns
    (PromotionSchedule.arithmeticRuns_of_promotionRuns (promotionRuns_of_seed h))

end R3.PositiveSeedIteration
