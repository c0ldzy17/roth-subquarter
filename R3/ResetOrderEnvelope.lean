import R3.RichOrders

/-! Uniform control of moment orders across all cold steps and a bounded
number of rich restarts. Its constants depend only on the fixed slope c and
the permitted number of rejections. -/
namespace R3.ResetOrderEnvelope
open RichOrders

noncomputable def bound (c : ℝ) : ℕ → ℕ
  | 0 => 2
  | m+1 => max (bound c m) (nextOrder (bound c m) (c/16) ⌈1/c⌉₊)

theorem monotone (c : ℝ) : Monotone (bound c) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem two_le (c : ℝ) (m : ℕ) : 2 ≤ bound c m := (monotone c) (Nat.zero_le m)

theorem degree_upper {q c : ℝ} (hc : 0<c) (hq : 1+c≤q) :
    degree (q/(q-1)) ≤ ⌈1/c⌉₊ := by
  have q1 : 0<q-1 := by linarith
  have iden : q/(q-1) - 1 = 1/(q-1) := by field_simp; ring
  unfold degree
  rw [iden]
  exact Nat.ceil_mono (one_div_le_one_div_of_le hc (by linarith))

theorem next_le {c t q d : ℝ} (m : ℕ) (hc : 0<c) (ht : t≤bound c m)
    (hq : 1+c≤q) (hd : c/16≤d) :
    nextOrder t d (degree (q/(q-1))) ≤ bound c (m+1) := by
  have hp : 0 < c/16 := by positivity
  have hd0 : 0 < d := hp.trans_le hd
  have kd : ((degree (q/(q-1)):ℕ):ℝ)≤⌈1/c⌉₊ := by exact_mod_cast degree_upper hc hq
  change _ ≤ max _ _
  apply le_trans _ (le_max_right _ _)
  unfold nextOrder
  apply max_le_max_left
  apply Nat.ceil_mono
  apply le_trans (div_le_div_of_nonneg_right (show
    4*(t+1+((degree (q/(q-1)):ℝ)+1)+Real.log 512) ≤
      4*((bound c m:ℝ)+1+((⌈1/c⌉₊:ℝ)+1)+Real.log 512) by linarith) hd0.le)
  exact div_le_div_of_nonneg_left (by positivity) hp hd

theorem cold_le {c t : ℝ} (m : ℕ) (hc : c≤1) (ht : t≤bound c m) :
    max 2 (t-1/2) ≤ (bound c m:ℝ) ∧ 1+c ≤ (bound c m:ℝ) := by
  have lo : (2:ℝ) ≤ bound c m := by exact_mod_cast two_le c m
  exact ⟨max_le lo (by linarith), by linarith⟩

/-- During a cold epoch one may take any number of half-descents or fixed
small-order calls. Only a rich restart increases the rejection count. -/
inductive Reach (c : ℝ) : ℕ → ℝ → Prop
  | start : Reach c 0 2
  | descent {m t} : Reach c m t → Reach c m (max 2 (t-1/2))
  | small {m t} : Reach c m t → Reach c m (1+c)
  | reset {m t q d} : Reach c m t → 1+c≤q → c/16≤d →
      Reach c (m+1) (nextOrder t d (degree (q/(q-1))))

theorem bounded {c t : ℝ} {m m₀ : ℕ} (hc : 0<c) (hc1 : c≤1)
    (h : Reach c m t) (budget : m≤m₀) : t ≤ bound c m₀ := by
  suffices t ≤ bound c m from this.trans (Nat.cast_le.mpr ((monotone c) budget))
  clear budget m₀
  induction h with
  | start => norm_num [bound]
  | descent _ ih => exact (cold_le _ hc1 ih).1
  | small _ ih => exact (cold_le _ hc1 ih).2
  | reset _ hq hd ih => exact_mod_cast next_le _ hc ih hq hd

end R3.ResetOrderEnvelope
