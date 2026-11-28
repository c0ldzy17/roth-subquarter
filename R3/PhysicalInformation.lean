import R3.CenteredExperiment

/-! Chain rule for centered batches and the actual stopped predictive-information bound. -/
open Finset
open scoped BigOperators Pointwise
namespace R3.RealShiftLaw
open AdaptiveEntropy
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem entropy_reindex {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    entropy (fun x => f (e x)) = entropy f := by
  unfold entropy
  rw [Equiv.sum_comp e (fun y => f y*Real.log (f y))]

theorem entropy_joint {X Y : Type*} [Fintype X] [Fintype Y] (a : Law X) (b : X→Law Y) :
    entropy (fun z : X×Y => a.val z.1 * (b z.1).val z.2) =
      entropy a.val + ∑ x, a.val x * entropy (b x).val := by
  have term (x y) : (a.val x*(b x).val y) * Real.log (a.val x*(b x).val y) =
      (b x).val y*(a.val x*Real.log (a.val x)) +
      a.val x*((b x).val y*Real.log ((b x).val y)) := by
    by_cases h1 : a.val x=0
    · simp [h1]
    by_cases h2 : (b x).val y=0
    · simp [h2]
    rw [Real.log_mul h1 h2]
    ring
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp_rw [term, sum_add_distrib, ←sum_mul, Law.total, one_mul, ←mul_sum, mul_neg,
    sum_neg_distrib]
  ring

theorem batch_append (p : Law G) (m l : ℕ) (y : G) (z : (Fin m→G) × (Fin l→G)) :
    (noisyBatch p (m+l) y).val (Fin.appendEquiv m l z) =
      (noisyBatch p m y).val z.1*(noisyBatch p l y).val z.2 := by
  change (∏ i, p.val (Fin.append z.1 z.2 i-y)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem entropy_batch_add (p : Law G) (m l : ℕ) (y : G) :
    entropy (noisyBatch p (m+l) y).val =
      entropy (noisyBatch p m y).val + entropy (noisyBatch p l y).val := by
  rw [←entropy_reindex (Fin.appendEquiv m l)]
  simp_rw [batch_append]
  rw [entropy_joint _ (fun _ => noisyBatch p l y), ←sum_mul, Law.total, one_mul]

theorem batch_one_entropy (p : Law G) (y : G) : entropy (noisyBatch p 1 y).val = entropy p.val := by
  let e := (Equiv.funUnique (Fin 1) G).symm
  rw [←entropy_reindex e]
  have eq (z:G) : (noisyBatch p 1 y).val (e z) = p.val (z-y) := by
    simp [noisyBatch,e]
  simp_rw [eq]
  unfold entropy
  congr 1
  exact shift_sum (fun x => p.val x * Real.log (p.val x)) y

theorem entropy_batch (p : Law G) (m : ℕ) (y : G) :
    entropy (noisyBatch p m y).val = (m:ℝ)*entropy p.val := by
  induction m with
  | zero => simp [noisyBatch, entropy]
  | succ m ih => rw [entropy_batch_add,ih,batch_one_entropy]; push_cast; ring

theorem info_as_observed (a p : Law G) (m : ℕ) :
    relativeInfo a p m = entropy (relativeObs a p m).val - (m:ℝ)*entropy p.val := by
  unfold relativeInfo relativeObs
  rw [info_entropy]
  simp_rw [entropy_batch, ←sum_mul, Law.total, one_mul]

theorem observation_append (a p : Law G) (m l : ℕ) (z : (Fin m→G) × (Fin l→G)) :
    (relativeObs a p (m+l)).val (Fin.appendEquiv m l z) =
      (relativeObs a p m).val z.1 *
        (observation (relativePost a p m z.1) (noisyBatch p l)).val z.2 := by
  change (∑ y, (reflected a).val y * (noisyBatch p (m+l) y).val _) =
    (relativeObs a p m).val z.1 * ∑ y, (relativePost a p m z.1).val y * _
  simp only [batch_append,mul_sum,←mul_assoc,relativeObs,relativePost,bayes]

theorem entropy_observation_add (a p : Law G) (m l : ℕ) :
    entropy (relativeObs a p (m+l)).val = entropy (relativeObs a p m).val +
      ∑ z, (relativeObs a p m).val z * entropy
        (predictiveBatch l (fun z => (relativePost a p m z).val) p.val z) := by
  rw [←entropy_reindex (Fin.appendEquiv m l)]
  simp only [observation_append]
  exact entropy_joint (relativeObs a p m)
    (fun z => observation (relativePost a p m z) (noisyBatch p l))

/-- The next block's information costs at most its length times entropy growth
under the posterior displacement constructed from the previous block. -/
theorem information_increment (a p : Law G) (m l : ℕ) :
    relativeInfo a p (m+l) - relativeInfo a p m ≤
      (l:ℝ) * (entropy (p.smooth (displacement a p m)).val - entropy p.val) := by
  let μ := relativeObs a p m
  let φ := relativePost a p m
  have e := predictive_information l μ.val (fun z => (φ z).val) p.val
    μ.nonneg μ.total (fun z => (φ z).nonneg) (fun z => (φ z).total) p.nonneg p.total
  have eq : reemission μ.val (fun z => (φ z).val) p.val = (p.smooth (displacement a p m)).val := by
    funext x
    rw [reemission_convolution]
    change _ = ∑ d, (displacement a p m).val d * p.val (x-d)
    simp only [physical_posterior,μ,φ]
  rw [eq] at e
  rw [info_as_observed,info_as_observed,entropy_observation_add]
  push_cast
  dsimp only [μ,φ] at e
  linarith only [e]

/-- Starting with an empty batch has zero information, including for atomic noises. -/
theorem empty_information (a p : Law G) : relativeInfo a p 0 = 0 := by
  rw [info_as_observed]
  have eq : (relativeObs a p 0).val = fun _ => 1 := by
    funext z
    change (∑ y, (reflected a).val y * ∏ i : Fin 0, p.val (z i-y)) = _
    simp [(reflected a).total]
  simp [eq,entropy]

theorem fixed_dyadic_price (a p : Law G) (m b : ℕ) (hm : 0<m) {A Q : ℝ}
    (base : relativeInfo a p m ≤ Q)
    (stopped : ∀ j<b, let k := 2^j*m
      entropy (p.smooth (displacement a p k)).val - entropy p.val ≤ A/k) :
    relativeInfo a p (2^b*m) ≤ Q+(b:ℝ)*A := by
  apply dyadic_information (relativeInfo a p) m b base
  intro j hj
  let k := 2^j*m
  have hk : (0:ℝ)<k := by exact_mod_cast Nat.mul_pos (pow_pos (by decide) _) hm
  have inc := information_increment a p k k
  have hg := (le_div_iff₀ hk).mp (stopped j hj)
  rw [show 2^(j+1)*m=k+k by dsimp [k]; ring]
  linarith only [inc,hg]

end R3.RealShiftLaw
