import R3.AdaptiveEntropy

/-! # Existence of a finite adaptive stopping trajectory

The transition maps can act on a pair of probability laws; only their
source entropy is used to choose the next sample size. -/

open Finset
open scoped BigOperators
namespace R3.AdaptiveEntropy

/-- Construct the actual choices, and stop before N updates. The state
function H is any source entropy having the displayed finite-horizon
budget. A pathwise budget as opposed to a global bound is enough. -/
theorem stopping_trajectory {S : Type*} (start : S) (D : Finset ℕ) (step : S→ℕ→S)
    (H : S→ℝ) {A Q : ℝ} (hA : 0 < A) {M N : ℕ} (_hM : 0<M)
    (hD : ∀ m∈D, 0<m ∧ m≤M) (hlen : Q < (N:ℝ)*(A/M))
    (hbudget : ∀ (x : ℕ→S), x 0=start →
      (∀ j<N, x (j+1)=x j ∨ ∃ m∈D, x (j+1)=step (x j) m) →
      ∀ j≤N, H (x j)-H start≤Q) :
    ∃ (x : ℕ→S) (size : ℕ→ℕ) (n : ℕ), x 0=start ∧ n<N ∧
      (∀ i<n, size i∈D ∧ x (i+1)=step (x i) (size i) ∧
          A/(size i) < H (x (i+1))-H (x i)) ∧
      (∀ m∈D, H (step (x n) m)-H (x n) ≤ A/m) ∧
      (∑ i∈range n,(1:ℝ)/size i) ≤ Q/A := by
  classical
  let bad := fun (x : S) (m : ℕ) => m∈D ∧ A/m < H (step x m)-H x
  let pick := fun x => if h : ∃ m, bad x m then Classical.choose h else 0
  let go := fun x => if ∃ m, bad x m then step x (pick x) else x
  let x := fun n : ℕ => go^[n] start
  have x0 : x 0=start := rfl
  have next (i : ℕ) : x (i+1)=go (x i) := Function.iterate_succ_apply' .. 
  have goodpick {a : S} (h : ∃ m, bad a m) : bad a (pick a) := by
    simpa only [pick,dite_eq_left h] using Classical.choose_spec h
  have legal (i : ℕ) : x (i+1)=x i ∨ ∃ m∈D, x (i+1)=step (x i) m := by
    rw [next]
    by_cases h : ∃ m,bad (x i) m
    · exact Or.inr ⟨pick (x i),(goodpick h).1,ite_eq_left h⟩
    · exact Or.inl (ite_eq_right h)
  have cap := hbudget x x0 (fun i _ => legal i)
  have tel (n : ℕ) : (∑ i ∈ range n, (H (x (i+1))-H (x i)))=H (x n)-H start := by
    induction n with
    | zero => simp [x0]
    | succ n ih => rw [sum_range_succ,ih]; ring
  have stop : ∃ i, i<N ∧ ¬∃ m, bad (x i) m := by
    by_contra! h
    have low : (N:ℝ)*(A/M) ≤ ∑ i∈range N, (H (x (i+1))-H (x i)) := by
      calc
        _ = ∑ _i∈range N, A/(M:ℝ) := by simp
        _ ≤ _ := sum_le_sum (fun i hi => by
          have hb := h i (mem_range.mp hi)
          let m := pick (x i)
          have g := goodpick hb
          have hden := hD m g.1
          have cmp : A/(M:ℝ) ≤ A/(m:ℝ) :=
            div_le_div_of_nonneg_left hA.le (by exact_mod_cast hden.1) (by exact_mod_cast hden.2)
          rw [next,show go (x i)=step (x i) m from ite_eq_left hb]
          exact cmp.trans g.2.le)
    rw [tel] at low
    exact (not_le_of_gt hlen) (low.trans (cap N le_rfl))
  let n := Nat.find stop
  have sn := Nat.find_spec stop
  have before (i : ℕ) (hi : i<n) : ∃ m, bad (x i) m := by
    by_contra h
    exact (Nat.find_min stop hi) ⟨hi.trans sn.1,h⟩
  have run (i : ℕ) (hi : i<n) :
      pick (x i)∈D ∧ x (i+1)=step (x i) (pick (x i)) ∧
        A/(pick (x i)) < H (x (i+1))-H (x i) := by
    have h := before i hi
    have e : x (i+1)=step (x i) (pick (x i)) := (next i).trans (ite_eq_left h)
    exact ⟨(goodpick h).1,e,e ▸ (goodpick h).2⟩
  refine ⟨x,fun i=>pick (x i),n,x0,sn.1,run,?_,?_⟩
  · intro m hm
    exact le_of_not_gt (fun h=>sn.2 ⟨m,hm,h⟩)
  · apply adaptive_reciprocal (range n) (fun i=>H (x (i+1))-H (x i)) (fun i=>(1:ℝ)/pick (x i)) hA
    · intro i hi
      simpa only [mul_one_div] using (run i (mem_range.mp hi)).2.2.le
    · rw [tel]
      exact cap n sn.1.le

end R3.AdaptiveEntropy
