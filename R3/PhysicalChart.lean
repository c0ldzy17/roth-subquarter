import R3.TerminalBohrCount
import R3.ReachableArithmetic

/-! Physical states for the reachable-state iteration. Each state carries an
actual progression-free set in a cyclic Bohr window. Recentered restrictions
preserve the arithmetic constraint and their log gain is exactly the decrease
in log inverse relative density. -/

open Finset
namespace R3.PhysicalChart

structure Frame (n : ℕ) where
  rank : ℕ
  freq : Fin rank → ZMod n →+ ZMod n
  width : Fin rank → ℕ
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1
  fits : ∀ i, radius*n ≤ (width i : ℝ)+1

noncomputable def Frame.window {n : ℕ} [NeZero n] (B : Frame n) : Finset (ZMod n) :=
  Bohr.window B.freq B.width

theorem Frame.window_nonempty {n : ℕ} [NeZero n] (B : Frame n) : B.window.Nonempty :=
  ⟨0, Bohr.zero_mem _ _⟩

structure State (n : ℕ) [NeZero n] where
  frame : Frame n
  A : Finset (ZMod n)
  contained : A ⊆ frame.window
  live : A.Nonempty
  free : ThreeAPFree (A : Set (ZMod n))

variable {n : ℕ} [NeZero n]

noncomputable def State.density (s : State n) : ℝ :=
  (s.A.card : ℝ)/s.frame.window.card

theorem State.density_pos (s : State n) : 0 < s.density :=
  div_pos (by exact_mod_cast s.live.card_pos) (by exact_mod_cast s.frame.window_nonempty.card_pos)

theorem State.density_le_one (s : State n) : s.density ≤ 1 := by
  apply (div_le_one (by exact_mod_cast s.frame.window_nonempty.card_pos : (0:ℝ)<s.frame.window.card)).2
  exact_mod_cast card_le_card s.contained

/-- Including the logarithm of the rank in the width pays for the last
polynomial-in-rank shrinkage of the two counting windows. -/
noncomputable def Frame.logWidth (B : Frame n) : ℝ :=
  Real.log ((2+B.rank : ℝ)/B.radius)

omit [NeZero n] in
theorem Frame.logWidth_nonneg (B : Frame n) : 0 ≤ B.logWidth := by
  apply Real.log_nonneg
  apply (one_le_div B.radius_pos).2
  have hr : (0:ℝ) ≤ B.rank := by positivity
  linarith [B.radius_le]

noncomputable def State.profile (s : State n) : ReachableArithmetic.Profile where
  deficit := Real.log s.density⁻¹
  rank := s.frame.rank
  logRadius := s.frame.logWidth
  deficit_nonneg := Real.log_nonneg ((one_le_inv₀ s.density_pos).2 s.density_le_one)
  rank_nonneg := by positivity
  width_nonneg := by linarith [s.frame.logWidth_nonneg]

noncomputable def State.next (s : State n) (B : Frame n) (a : ZMod n)
    (hlive : (CyclicExtremizer.restrictAt s.A B.window a).Nonempty) : State n where
  frame := B
  A := CyclicExtremizer.restrictAt s.A B.window a
  contained := filter_subset .. 
  live := hlive
  free := CyclicExtremizer.free_restrictAt s.free B.window a

theorem State.profile_drop (s t : State n) :
    s.profile.deficit - t.profile.deficit = Real.log (t.density/s.density) := by
  change Real.log s.density⁻¹ - Real.log t.density⁻¹ = _
  rw [Real.log_inv, Real.log_inv, Real.log_div t.density_pos.ne' s.density_pos.ne']
  ring

/-- The next actual density can be compared without choosing an artificial
log gain. The cardinals here are those of the two physical restrictions. -/
theorem State.log_gain {s t : State n} {g : ℝ} (hg : 0 < g)
    (hcount : g*((s.A.card:ℝ)*t.frame.window.card) ≤ (t.A.card:ℝ)*s.frame.window.card) :
    Real.log g ≤ s.profile.deficit - t.profile.deficit := by
  rw [State.profile_drop]
  apply Real.log_le_log hg
  apply (le_div_iff₀ s.density_pos).2
  unfold State.density
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀
    (by exact_mod_cast s.frame.window_nonempty.card_pos : (0:ℝ)<s.frame.window.card)
    (by exact_mod_cast t.frame.window_nonempty.card_pos : (0:ℝ)<t.frame.window.card)).2
  simpa only [mul_assoc] using hcount

noncomputable def fullFrame (n : ℕ) [NeZero n] : Frame n where
  rank := 1
  freq := fun _ => 0
  width := fun _ => n-1
  radius := 1
  radius_pos := by norm_num
  radius_le := le_rfl
  fits := by
    intro i
    have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
    norm_num
    exact_mod_cast (by omega : n ≤ n-1+1)

@[simp] theorem full_window : (fullFrame n).window = univ :=
  Bohr.full_window _

noncomputable def fullState (A : Finset (ZMod n)) (hA : A.Nonempty)
    (hf : ThreeAPFree (A : Set (ZMod n))) : State n where
  frame := fullFrame n
  A := A
  contained := by simp
  live := hA
  free := hf

/-- There is a physical rank-one starting state in Z/(2N+1), with the exact
extremal size from [1,N] and all three initial inequalities for the run. -/
theorem exists_full_start (N : ℕ) (hN : 0<N) :
    ∃ s : State (2*N+1), s.frame = fullFrame (2*N+1) ∧ s.A.card = rothNumberNat N ∧
      s.profile.deficit ≤ 2+R3.deficit N ∧ s.profile.rank = 1 ∧
      1+s.profile.logRadius ≤ 3 := by
  obtain ⟨A,hcard,hfree,_⟩ := CyclicExtremizer.exists_cyclic_extremizer N
  have hr := R3.roth_pos hN
  have live : A.Nonempty := card_pos.mp (by rw [hcard]; exact_mod_cast hr)
  refine ⟨fullState A live hfree, rfl, hcard, ?_, by simp [fullState, State.profile, fullFrame], ?_⟩
  · have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hbase : (2*(N:ℝ)+1)/(rothNumberNat N) ≤ 3*((N:ℝ)/(rothNumberNat N)) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hr.le
      have := (show (1:ℝ)≤N by exact_mod_cast hN)
      linarith
    have h := Real.log_le_log (div_pos (by positivity) hr) hbase
    have hl : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    rw [Real.log_mul (by norm_num) (div_pos hn hr).ne'] at h
    change Real.log (((A.card:ℝ)/((fullFrame (2*N+1)).window.card:ℝ))⁻¹) ≤ _
    simp only [full_window, card_univ, ZMod.card, hcard, inv_div, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    unfold R3.deficit
    linarith
  · change 1+Real.log ((2+(1:ℕ):ℝ)/1) ≤ 3
    norm_num
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    linarith

theorem exists_start (N : ℕ) (hN : 0<N) :
    ∃ s : State (2*N+1), s.A.card = rothNumberNat N ∧
      s.profile.deficit ≤ 2+R3.deficit N ∧ s.profile.rank = 1 ∧
      1+s.profile.logRadius ≤ 3 := by
  obtain ⟨s,_,h⟩ := exists_full_start N hN
  exact ⟨s,h⟩

end R3.PhysicalChart
