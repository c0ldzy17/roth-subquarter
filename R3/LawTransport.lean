import R3.LawFourier
import R3.HitIndicatorBridge

/-! # Fixing a translate after arbitrary displacement smoothings

The receiver and the observed source are independent probability laws. A
retained smoothing can be charged only on the chosen physical window:
the finite averaging argument below drops an arbitrary preceding law and
the terminal repeated steps by selecting one translate of the original test.
-/
open Finset
namespace R3.LawFourier
open RealShiftLaw (Law)
variable {n : ℕ} [NeZero n]

theorem forward_comm (p q : Law (G n)) (f : G n → ℝ) (x : G n) :
    forward p (forward q f) x = forward q (forward p f) x := by
  unfold forward
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show x+j+i=x+i+j by abel]
  ring

theorem forward_smooth (p q : Law (G n)) (f : G n → ℝ) (x : G n) :
    forward (p.smooth q) f x = forward q (forward p f) x := by
  unfold forward RealShiftLaw.Law.smooth AdaptiveEntropy.convMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←Equiv.sum_comp (Equiv.addRight i) (fun y => q.val i*p.val (y-i)*f (x+y)), mul_sum]
  apply sum_congr rfl
  intro j _
  simp [mul_assoc,add_comm,add_left_comm]

theorem steps_forward (p q : Law (G n)) (k : ℕ) (f : G n→ℝ) (x : G n) :
    steps p k (forward q f) x = forward q (steps p k f) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [steps,funext ih]
    exact forward_comm p q _ x

theorem forward_mono (p : Law (G n)) {f g : G n → ℝ} (cmp : ∀ y,f y ≤ g y) (x : G n) :
    forward p f x ≤ forward p g x :=
  sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (cmp _) (p.nonneg d))

theorem forward_const (p : Law (G n)) (c : ℝ) (x : G n) : forward p (fun _ => c) x = c := by
  unfold forward; rw [←sum_mul,p.total,one_mul]

theorem steps_cap (p : Law (G n)) (k : ℕ) (f : G n → ℝ) (c : ℝ) (cap : ∀ z,f z ≤ c)
    (x : G n) : steps p k f x ≤ c := by
  induction k generalizing x with
  | zero => exact cap x
  | succ k ih => exact (forward_mono p ih x).trans_eq (forward_const p c x)

theorem steps_shift (p : Law (G n)) (k : ℕ) (f : G n → ℝ) (b x : G n) :
    steps p k (fun y => f (y+b)) x = steps p k f (x+b) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [steps,forward,ih]
    apply sum_congr rfl
    intro d _
    rw [show x+d+b=x+b+d by abel]

/-- The K-posterior can be applied to the receiver side or the signal side. -/
theorem steps_dual (p q : Law (G n)) (k : ℕ) (f : G n→ℝ) (x : G n) :
    forward ((fun t : Law (G n) => t.smooth p)^[k] q) f x = forward q (steps p k f) x := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih,forward_smooth,steps,forward_comm]

theorem window_expect (V : Finset (G n)) (hv : V.Nonempty) (f : G n → ℝ) (x : G n) :
    forward (RealShiftLaw.uniform V hv) f x = (∑ b ∈ V, f (x+b))/V.card := by
  exact EntropyLevel.uniform_expect V (fun b => f (x+b))

/-- The mass of a literal translated mark agrees with the bounded real
observable used by the posterior walk. -/
theorem mark_at (p : Law (G n)) (H : Finset (G n)) (a : G n) :
    (∑ x ∈ H, p.val (x-a)) = forward p (EntropyLevel.marked H) a := by
  classical
  calc
    _ = ∑ x, p.val (x-a) * EntropyLevel.marked H x := by simp [EntropyLevel.marked]
    _ = _ := by
      rw [←Equiv.sum_comp (Equiv.addRight a) (fun x => p.val (x-a)*EntropyLevel.marked H x)]
      simp [forward,add_comm]

/-- For a probability smoothing of an original receiver, per-shift
retention on V supplies a single translate after retaining the uniform V
but erasing both the earlier history law and the repeated small shifts. -/
theorem fix_translate (q prior K : Law (G n)) (k : ℕ) (V : Finset (G n))
    (hv : V.Nonempty) (f : G n→ℝ) {h : ℝ}
    (hold : ∀ b ∈ V, h ≤ forward (q.smooth prior) (steps K k f) b) :
    ∃ a, h ≤ forward (RealShiftLaw.uniform V hv) (forward q f) a := by
  classical
  let v := RealShiftLaw.uniform V hv
  let g := forward v (forward q f)
  obtain ⟨a,_,best⟩ := exists_max_image (univ : Finset (G n)) g univ_nonempty
  refine ⟨a,?_⟩
  have start : h ≤ forward v (forward (q.smooth prior) (steps K k f)) 0 := by
    rw [window_expect]
    simp only [zero_add]
    have pc : 0 < (V.card:ℝ) := by exact_mod_cast hv.card_pos
    rw [le_div_iff₀ pc]
    simpa [mul_comm] using sum_le_sum (s := V) (fun b hb => hold b hb)
  have eq : forward v (forward (q.smooth prior) (steps K k f)) 0 =
      forward prior (steps K k g) 0 := by
    rw [funext (forward_smooth q prior _),forward_comm v prior]
    have stmt : forward v (forward q (steps K k f)) = steps K k g := by
      funext x
      change _ = steps K k (forward v (forward q f)) x
      rw [steps_forward K v k (forward q f),funext (steps_forward K q k f)]
    rw [stmt]
  rw [eq] at start
  exact start.trans ((forward_mono prior (fun x => steps_cap K k g (g a)
    (fun z => best z (mem_univ z)) x) 0).trans_eq (forward_const prior (g a) 0))

/-- A physical covering mark statement on original source and receiver,
including the single fixed terminal translate in the group. -/
theorem original_mark (u q prior K : Law (G n)) (k : ℕ) (V H : Finset (G n))
    (hv : V.Nonempty) {h : ℝ}
    (hold : ∀ b ∈ V, h ≤ forward (q.smooth prior)
      (steps K k (forward u (EntropyLevel.marked H))) b) :
    ∃ a, h ≤ ∑ x ∈ H, ((u.smooth q).smooth (RealShiftLaw.uniform V hv)).val (x-a) := by
  obtain ⟨a,hit⟩ := fix_translate q prior K k V hv (forward u (EntropyLevel.marked H)) hold
  refine ⟨a,?_⟩
  rw [mark_at,forward_smooth,funext (forward_smooth u q _)]
  exact hit

end R3.LawFourier
