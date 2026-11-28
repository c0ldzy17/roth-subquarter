import R3.TangentBudget
import R3.PromotionSchedule

/-! Finite search through fixed-order decreases and repeated small-order changes. Every
successor is a witness returned by the local call and its budget is charged on that path. -/
open Filter
namespace R3.ColdEpoch
open PromotionSchedule

theorem trace_extend {S : Type*} {r : S→S→Prop} {i j : ℕ} {x y z : S}
    (h : Trace r i x y) (g : Trace r j y z) : Trace r (i+j) x z := by
  induction g with
  | nil => simpa using h
  | snoc a edge ih => simpa [Nat.add_assoc] using (ih h).snoc edge

/-- Prepare the order for a fixed number of calls, preserving the actual
path when an earlier rich or terminal exit is found. -/
theorem bounded_prepare {S : Type*} (start : S) (step : S→S→Prop)
    (exit : ℕ→S→Prop) (legal : ℕ→S→Prop) (P : S→ℝ)
    {D : ℝ} (hD : 0≤D) (N : ℕ) (initial : legal 0 start)
    (call : ∀ i<N, ∀ s, Trace step i start s → legal i s →
      P s≤D^i*P start → exit i s ∨ ∃ y, step s y ∧ legal (i+1) y ∧ P y≤D*P s) :
    (∃ i<N, ∃ s, Trace step i start s ∧ legal i s ∧ P s≤D^i*P start ∧ exit i s) ∨
      ∃ s, Trace step N start s ∧ legal N s ∧ P s≤D^N*P start := by
  have adv : ∀ k≤N,
      (∃ i<k, ∃ s, Trace step i start s ∧ legal i s ∧ P s≤D^i*P start ∧ exit i s) ∨
        ∃ s, Trace step k start s ∧ legal k s ∧ P s≤D^k*P start := by
    intro k
    induction k with
    | zero => exact fun _ => Or.inr ⟨start,Trace.nil _,initial,by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨i,hi,s,rest⟩|⟨s,path,valid,cost⟩
      · exact Or.inl ⟨i,by omega,s,rest⟩
      rcases call k (by omega) s path valid cost with done|⟨y,edge,next,up⟩
      · exact Or.inl ⟨k,by omega,s,path,valid,cost,done⟩
      right
      exact ⟨y,path.snoc edge,next,up.trans ((mul_le_mul_of_nonneg_left cost hD).trans_eq
        (by rw [pow_succ]; ring))⟩
  exact adv N le_rfl

/-- Select a physical exit at small order. The bound on the work budget is uniform over
the logarithmically many intermediate steps and is available as input to each call. -/
theorem search {S : Type*} (start : S) (step : S→S→Prop)
    (valid : ℕ→S→Prop) (done : ℕ→S→Prop) (a P : S→ℝ)
    {G B ρ K a₀ : ℝ} (hG : 1<G) (hB : 0≤B) (hρ : 0≤ρ)
    (compare : B≤G^ρ) (ha : 0<a₀) (hP : 0≤P start) (hs : a₀≤a start)
    (N : ℕ) (spent : K<G^N*a₀) (at0 : valid 0 start)
    (cap : ∀ i≤N, ∀ s, Trace step i start s → valid i s → a s≤K)
    (call : ∀ i<N, ∀ s, Trace step i start s → valid i s →
      P s≤(K/a₀)^ρ*P start → done i s ∨
        ∃ y, step s y ∧ valid (i+1) y ∧ G*a s≤a y ∧ P y≤B*P s) :
    ∃ i<N, ∃ s, Trace step i start s ∧ valid i s ∧
      P s≤(K/a₀)^ρ*P start ∧ done i s := by
  have g0 : 0≤G := by linarith
  let ok (i : ℕ) (s : S) := valid i s ∧ G^i*a₀≤a s
  have price (i : ℕ) (s : S) (bound : a s≤K) (strength : G^i*a₀≤a s)
      (cost : P s≤B^i*P start) : P s≤(K/a₀)^ρ*P start := by
    apply cost.trans
    apply mul_le_mul_of_nonneg_right _ hP
    calc
      B^i ≤ (G^ρ)^i := pow_le_pow_left₀ hB compare _
      _ = (G^i)^ρ := by
        rw [←Real.rpow_mul_natCast g0, ←Real.rpow_natCast_mul g0]
        rw [mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg g0 i) ((le_div_iff₀ ha).2
        (strength.trans bound)) hρ
  rcases bounded_prepare start step done ok P hB N ⟨at0,by simpa using hs⟩
      (fun i hi s path good paid => by
        rcases call i hi s path good.1 (price i s (cap i hi.le s path good.1) good.2 paid) with
          h|⟨y,edge,hy,grow,fee⟩
        · exact Or.inl h
        · refine Or.inr ⟨y,edge,⟨hy,?_⟩,fee⟩
          have h := mul_le_mul_of_nonneg_left good.2 g0
          rw [pow_succ]
          nlinarith only [h,grow]) with ⟨i,hi,s,path,ok',c,ex⟩|⟨s,path,ok',_⟩
  · exact ⟨i,hi,s,path,ok'.1,price i s (cap i hi.le s path ok'.1) ok'.2 c,ex⟩
  · exact False.elim (spent.not_ge (ok'.2.trans (cap N le_rfl s path ok'.1)))

/-- Explicit iteration horizon, logarithmic in the source cap. -/
noncomputable def horizon (G K a₀ : ℝ) := ⌈Real.log (K/a₀)/Real.log G⌉₊+1

theorem horizon_spent {G K a₀ : ℝ} (hG : 1<G) (hK : 0<K) (ha : 0<a₀) :
    K<G^(horizon G K a₀)*a₀ := by
  have gr := Real.log_pos hG
  have hg : 0<G := by linarith
  have h : Real.log (K/a₀)/Real.log G < (horizon G K a₀:ℝ) := by
    unfold horizon
    push_cast
    linarith only [Nat.le_ceil (Real.log (K/a₀)/Real.log G)]
  have l := (div_lt_iff₀ gr).mp h
  rw [← Real.log_pow] at l
  exact (div_lt_iff₀ ha).mp ((Real.log_lt_log_iff (div_pos hK ha) (pow_pos hg _)).mp l)

end R3.ColdEpoch
