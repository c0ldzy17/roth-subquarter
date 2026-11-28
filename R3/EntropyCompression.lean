import R3.EntropyLevel
import R3.EntropyConvolution

/-! # Paying for a relative sampler by a high log-density level

A smoothed source gains at least half the selected log height whenever a
further probability convolution keeps half the original marked-set mass.
This applies to any actual sampler charging inversely in that mass.
-/
open Finset
namespace R3.EntropyLevel
open R3.AdaptiveEntropy

/-- Reference-size-normalized Shannon entropy deficit. -/
noncomputable def shannonDeficit {X : Type*} [Fintype X] (W : ℝ) (p : X → ℝ) : ℝ :=
  Real.log W - entropy p

theorem score_mean {X : Type*} [Fintype X] (p : X → ℝ) {W : ℝ}
    (hW : 0 < W) (hpn : ∑ x, p x = 1) :
    (∑ x, p x * Real.log (W * p x)) = shannonDeficit W p := by
  have pt x : p x * Real.log (W * p x) =
      p x * Real.log W + p x * Real.log (p x) := by
    by_cases h : p x = 0
    · simp [h]
    · rw [Real.log_mul hW.ne' h, mul_add]
  simp_rw [pt]
  rw [sum_add_distrib, ← sum_mul, hpn, one_mul]
  simp [shannonDeficit, entropy]

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Compute a source point whose value dominates the original smoothed
signal on a set. The auxiliary distribution may have arbitrary support. -/
theorem peak_of_mark (f k : G → ℝ) (H : Finset G)
    (hk : ∀ x, 0 ≤ k x) (hkn : ∑ x, k x = 1) :
    ∃ z : G, (∑ x ∈ H, convMass f k x) ≤ H.card * f z := by
  classical
  obtain ⟨z,_,hz⟩ := exists_mem_eq_sup' (s := (univ : Finset G)) univ_nonempty f
  have cap x : f x ≤ f z := (le_sup' f (mem_univ x)).trans_eq hz
  have cv x : convMass f k x ≤ f z := by
    unfold convMass
    calc
      _ ≤ ∑ t, k t * f z := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (cap _) (hk t)
      _ = f z := by rw [← sum_mul, hkn, one_mul]
  exact ⟨z, by simpa using sum_le_sum (fun x (_ : x ∈ H) => cv x)⟩

/-- A half-mass hit on a high literal level implies a peak of at least
exp(t)/2 on the source before the auxiliary is convolved. -/
theorem gain_of_retained (f k : G → ℝ) {W t κ : ℝ} (H : Finset G) (hH : H.Nonempty)
    (hW : 0 < W) (hk : ∀ x, 0 ≤ k x) (hkn : ∑ x, k x = 1)
    (hcontrast : (H.card : ℝ) * Real.exp t ≤ W * κ)
    (hretain : κ/2 ≤ ∑ x ∈ H, convMass f k x) :
    ∃ z : G, 0 < W * f z ∧ t - Real.log 2 ≤ Real.log (W * f z) := by
  obtain ⟨z,hz⟩ := peak_of_mark f k H hk hkn
  have hcard : 0 < (H.card : ℝ) := by exact_mod_cast card_pos.mpr hH
  have high : κ ≤ 2*(H.card : ℝ)*f z := by linarith
  have large : (H.card : ℝ) * Real.exp t ≤ H.card * (2 * (W * f z)) := by
    have hh := hcontrast.trans (mul_le_mul_of_nonneg_left high hW.le)
    convert hh using 1; ring
  have pos : 0 < W * f z := by
    have h := (mul_le_mul_iff_right₀ hcard).1 large
    linarith [Real.exp_pos t]
  have lower : Real.exp (t - Real.log 2) ≤ W*f z := by
    rw [Real.exp_sub,Real.exp_log (by norm_num : 0 < (2:ℝ))]
    have h := (mul_le_mul_iff_right₀ hcard).1 large
    linarith
  exact ⟨z,pos,(Real.le_log_iff_exp_le pos).2 lower⟩

/-- A relative hit cost converts to a cost per unit measured gain. -/
theorem rank_of_hit {D J t κ g rank B : ℝ} (hD : 0 < D) (hJ : 0 < J)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hgain : t/2 ≤ g)
    (hlevel : D/(2*J) ≤ t*κ) (hrank : 0 ≤ rank) (hfee : rank*κ ≤ B) :
    rank ≤ 4*J*B/D*g := by
  have hg : 0 ≤ g := by linarith
  have hterm : D ≤ (t*κ)*(2*J) := (div_le_iff₀ (by positivity)).1 hlevel
  have h1 : t*κ ≤ 2*(κ*g) := by nlinarith [mul_nonneg hκ (by linarith : 0 ≤ 2*g-t)]
  have hd : D ≤ (4*J)*(κ*g) := by nlinarith [mul_nonneg hJ.le (sub_nonneg.mpr h1)]
  have h2 : rank*D ≤ 4*J*((rank*κ)*g) := by
    have h := mul_le_mul_of_nonneg_left hd hrank
    convert h using 1; ring
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfee hg)
    (by positivity : 0 ≤ 4*J)
  rw [div_mul_eq_mul_div,le_div_iff₀ hD]
  nlinarith only [h2,h3]

/-- The same explicit level selected from the actual sum law works for every
subsequent sampler. The sampler supplies its realized rank times marked
probability and a lower bound on its retained mass. No upper bound on the
inverse probability or exponential cutoff occurs in the conclusion. -/
theorem entropy_priced_level (source outer : G → ℝ) {W D K : ℝ}
    (hW : 0 < W) (hs : ∀ z, 0 ≤ source z) (hsn : ∑ z, source z = 1)
    (ho : ∀ z, 0 ≤ outer z) (hon : ∑ z, outer z = 1)
    (hD : 4 * Real.log 2 ≤ D)
    (hmean : D ≤ shannonDeficit W (convMass source outer))
    (hcap : ∀ z, Real.log (W * convMass source outer z) ≤ K) :
    ∃ (t : ℝ) (H : Finset G), D/2 ≤ t ∧ H.Nonempty ∧
      H = level (fun z => Real.log (W * convMass source outer z)) t ∧
      ∀ (f k : G → ℝ) (rank B : ℝ), (∀ z, 0 ≤ k z) → (∑ z, k z = 1) →
        (∑ z ∈ H, convMass source outer z)/2 ≤ ∑ z ∈ H, convMass f k z →
        0 ≤ rank → rank * (∑ z ∈ H, convMass source outer z) ≤ B →
        ∃ z : G, 0 < W * f z ∧ t/2 ≤ Real.log (W * f z) ∧
          rank ≤ (4*(1 + Real.log (2*K/D)/Real.log 2)*B/D) * Real.log (W*f z) := by
  let p := convMass source outer
  have pn : ∑ z, p z = 1 := conv_normalized _ _ hsn hon
  have pp z : 0 ≤ p z := conv_nonneg _ _ hs ho z
  have score : D ≤ ∑ x, p x * Real.log (W * p x) := by
    rw [score_mean _ hW pn]; exact hmean
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have dpos : 0 < D := by linarith
  obtain ⟨t,H,ht,hH,hl,hchosen,hcontrast⟩ := from_cap p hW pp pn dpos score hcap
  refine ⟨t,H,ht,hH,hl,?_⟩
  intro f k rank B hk hkn hretain hrank hfee
  obtain ⟨z,hz,hg⟩ := gain_of_retained f k H hH hW hk hkn hcontrast hretain
  have gg : t/2 ≤ Real.log (W * f z) := by linarith
  refine ⟨z,hz,gg,?_⟩
  have meanCap := sum_le_sum (fun x (_ : x ∈ (univ : Finset G)) =>
    mul_le_mul_of_nonneg_left (hcap x) (pp x))
  change (∑ x, p x * Real.log (W * p x)) ≤ ∑ x, p x * K at meanCap
  rw [←sum_mul,pn,one_mul] at meanCap
  have dK := score.trans meanCap
  have ratio : 1 < 2*K/D := (lt_div_iff₀ dpos).2 (by linarith)
  have jpos : 0 < 1 + Real.log (2*K/D) / Real.log 2 := by
    have ratioPos := div_pos (Real.log_pos ratio) l2
    linarith
  exact rank_of_hit dpos jpos (sum_nonneg fun z _ => pp z) (by linarith) gg hchosen hrank hfee

end R3.EntropyLevel
