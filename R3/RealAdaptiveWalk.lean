import R3.RealShiftLaw
import R3.RichExtraction
import R3.AdaptiveStopping

/-! Hit preservation for actual successive posterior updates of the source and receiver. -/

open Finset Matrix
open scoped Pointwise BigOperators
namespace R3.RealShiftLaw
open AdaptiveEntropy RichExtraction
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def hit (p q : Law G) (v : G → ℝ) : ℝ := ∑ z, conv q.val p.val z * v z
noncomputable def signal (p : Law G) (v : G → ℝ) (i : G) := ∑ y, p.val (y-i)*v y

theorem hit_signal (p q : Law G) (v : G → ℝ) :
    hit p q v = ∑ i, q.val i * signal p v i := by
  unfold hit signal conv
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum]

theorem smooth_val (p k : Law G) : (p.smooth k).val = conv k.val p.val := rfl

theorem hit_both (p q k : Law G) (v : G → ℝ) :
    hit (p.smooth k) (q.smooth k) v = hit p ((q.smooth k).smooth k) v := by
  unfold hit
  simp_rw [smooth_val]
  rw [←conv_assoc (conv k.val q.val),conv_comm (conv k.val q.val) k.val]

noncomputable def iterateLaw (q k : Law G) : ℕ → Law G
  | 0 => q
  | l+1 => (iterateLaw q k l).smooth k

theorem walk_eq (a p q : Law G) (m t) (j : G) :
    (∑ i, q.val i * ((transition a p m)^t) i j) =
      (iterateLaw q (displacement a p m) t).val j := by
  induction t generalizing j with
  | zero => simp [iterateLaw, Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    simp_rw [←mul_assoc, ←sum_mul, ih]
    exact advance .. 

theorem hit_path (a p q : Law G) (v : G → ℝ) (hv : ∀ y, v y ∈ Set.Icc 0 1)
    {m k : ℕ} (hm : 0<m) (hk : 0<k) :
    let q' := iterateLaw q (displacement a p m) k
    (hit p q' v - hit p q v)^2 ≤ ((k:ℝ)/m)*(entropy q'.val - entropy q.val) := by
  have hh := real_weighted_path (fun i s => a.val (s-i)) (fun i y => p.val (y-i))
    (fun i s=>a.nonneg _) (fun i => (shift_sum _ _).trans a.total)
    (fun i y=>p.nonneg _) (fun i => (shift_sum _ _).trans p.total)
    m k hm hk v hv q.val q.nonneg q.total
  change ((∑ j, (∑ i, q.val i*((transition a p m)^k) i j)*signal p v j)-
    ∑ i, q.val i*signal p v i)^2 ≤ _ * (entropy (fun j =>
    ∑ i, q.val i*((transition a p m)^k) i j)-entropy q.val) at hh
  simpa only [walk_eq, hit_signal] using hh

theorem entropy_smooth (p k : Law G) : entropy p.val ≤ entropy (p.smooth k).val := by
  have h := entropy_mixture k.val (fun t x => p.val (x-t)) k.nonneg k.total
    (fun _ _ => p.nonneg _) (fun t => (shift_sum _ _).trans p.total)
  have he (t : G) : entropy (fun x => p.val (x-t)) = entropy p.val := by
    unfold entropy
    congr 1
    exact shift_sum (fun x => p.val x * Real.log (p.val x)) t
  change entropy p.val ≤ entropy (fun x => ∑ i, k.val i * p.val (x-i))
  simpa only [he, ←sum_mul, k.total, one_mul] using h

theorem double_update (a p q : Law G) (v : G → ℝ) (hv : ∀ y, v y ∈ Set.Icc 0 1)
    {m : ℕ} (hm : 0<m) :
    let k := displacement a p m
    |hit (p.smooth k) (q.smooth k) v - hit p q v| ≤
      2*Real.sqrt (entropy (q.smooth k).val - entropy q.val) * Real.sqrt ((1:ℝ)/m) := by
  let k := displacement a p m
  have hh := hit_path a p q v hv hm (by decide : 0<2)
  change (hit p ((q.smooth k).smooth k) v-hit p q v)^2 ≤
    ((2:ℝ)/m)*(entropy ((q.smooth k).smooth k).val-entropy q.val) at hh
  have di := diminishing q.val k.val q.nonneg k.nonneg k.total
  change entropy ((q.smooth k).smooth k).val - entropy (q.smooth k).val ≤
    entropy (q.smooth k).val - entropy q.val at di
  have hq := sub_nonneg.mpr (entropy_smooth q k)
  have hrec : 0 ≤ (1:ℝ)/m := by positivity
  have h2 : 0 ≤ (2:ℝ)/m := by positivity
  change |hit (p.smooth k) (q.smooth k) v-hit p q v| ≤ _
  rw [hit_both]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hrec]
  refine hh.trans ?_
  calc
    _ ≤ ((2:ℝ)/m)*(2*(entropy (q.smooth k).val-entropy q.val)) :=
      mul_le_mul_of_nonneg_left (by linarith only [di]) h2
    _ = _ := by ring

end R3.RealShiftLaw
