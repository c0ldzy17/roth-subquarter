import R3.PhysicalIteration

/-! Exact cost of changing the output window of an arithmetic increment.
Recentering inside the difference window preserves a quantified fraction of
the original density peak. The two windows can have unrelated frequencies. -/

open Finset
open scoped Pointwise
namespace R3.RecenteredPeak
open CyclicExtremizer PhysicalChart

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Count pairs (v,w) using the injective coordinates (v-w,w). -/
theorem count_fibers (A V W : Finset G) (a : G) :
    (restrictAt A V a).card * W.card ≤
      ∑ u ∈ V-W, (restrictAt A W (a+u)).card := by
  classical
  let E := (V-W).sigma fun u => restrictAt A W (a+u)
  let f (p : G × G) : Sigma (fun _ : G => G) := ⟨p.1-p.2,p.2⟩
  have bound : ((restrictAt A V a) ×ˢ W).card ≤ E.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨v,w⟩ hvw
      obtain ⟨hv,hw⟩ := mem_product.mp hvw
      obtain ⟨hvV,ha⟩ := mem_filter.mp hv
      apply mem_sigma.mpr
      refine ⟨mem_sub.mpr ⟨v,hvV,w,hw,rfl⟩,mem_filter.mpr ⟨hw,?_⟩⟩
      change (a+(v-w))+w ∈ A
      rwa [show (a+(v-w))+w = a+v by abel]
    · rintro ⟨v,w⟩ _ ⟨v',w'⟩ _ heq
      have first : v-w=v'-w' := congrArg Sigma.fst heq
      have second : w=w' := congrArg (fun x : Sigma (fun _ : G => G) => x.2) heq
      subst w'
      exact Prod.ext (sub_left_injective first) rfl
  simpa [E,card_sigma,card_product] using bound

/-- The same chosen translate satisfies the density price. No common center
or uniform distribution of the intersections is necessary. -/
theorem select_fiber (A V W : Finset G) (a : G) (hV : V.Nonempty) (hW : W.Nonempty) :
    ∃ u ∈ V-W, (restrictAt A V a).card * W.card ≤
      (V-W).card * (restrictAt A W (a+u)).card := by
  classical
  have ne : (V-W).Nonempty := hV.sub hW
  obtain ⟨u,hu,top⟩ := (V-W).exists_max_image (fun v => (restrictAt A W (a+v)).card) ne
  refine ⟨u,hu,(count_fibers A V W a).trans ?_⟩
  simpa using sum_le_sum top

variable {n : ℕ} [NeZero n]

/-- An attained gain on V survives changing to W whenever the difference set
V-W is at most e^loss times the size of V. This comparison charges just one
logarithmic loss, regardless of rank or the number of points in W. -/
theorem recenter_log_gain (s : State n) (V W : Frame n) (a : ZMod n)
    (h : (restrictAt s.A V.window a).Nonempty) {loss : ℝ}
    (expand : ((V.window-W.window).card:ℝ) ≤ Real.exp loss*V.window.card) :
    ∃ (b : ZMod n) (live : (restrictAt s.A W.window b).Nonempty),
      s.profile.deficit-(s.next V a h).profile.deficit-loss ≤
        s.profile.deficit-(s.next W b live).profile.deficit := by
  obtain ⟨u,_,selected⟩ := select_fiber s.A V.window W.window a V.window_nonempty W.window_nonempty
  let b := a+u
  have fv : (0:ℝ) < (restrictAt s.A V.window a).card := by exact_mod_cast h.card_pos
  have wp : (0:ℝ) < W.window.card := by exact_mod_cast W.window_nonempty.card_pos
  have vp : (0:ℝ) < V.window.card := by exact_mod_cast V.window_nonempty.card_pos
  have hr : ((restrictAt s.A V.window a).card:ℝ)*W.window.card ≤
      ((V.window-W.window).card:ℝ)*(restrictAt s.A W.window b).card := by exact_mod_cast selected
  have improved := hr.trans (mul_le_mul_of_nonneg_right expand
    (Nat.cast_nonneg (restrictAt s.A W.window b).card))
  have live : (restrictAt s.A W.window b).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at improved
    exact (not_lt_of_ge improved) (mul_pos fv wp)
  refine ⟨b,live,?_⟩
  have vp' := (s.next V a h).density_pos
  have wp' := (s.next W b live).density_pos
  have dens : (s.next V a h).density ≤ Real.exp loss*(s.next W b live).density := by
    change ((restrictAt s.A V.window a).card:ℝ)/V.window.card ≤
      Real.exp loss*(((restrictAt s.A W.window b).card:ℝ)/W.window.card)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ vp wp).2
    exact improved.trans_eq (by ring)
  have logdens := Real.log_le_log vp' dens
  rw [Real.log_mul (Real.exp_pos _).ne' wp'.ne',Real.log_exp] at logdens
  change Real.log s.density⁻¹ - Real.log (s.next V a h).density⁻¹ - loss ≤
    Real.log s.density⁻¹ - Real.log (s.next W b live).density⁻¹
  simp only [Real.log_inv]
  linarith

end R3.RecenteredPeak
