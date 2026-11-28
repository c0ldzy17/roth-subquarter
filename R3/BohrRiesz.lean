import R3.BohrSpan
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Expansion of a smoothed Riesz product on a separated frequency family.
All expectations in this file use point-mass normalization. -/

open scoped BigOperators
open Finset
namespace R3.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G]
abbrev Ch (G : Type*) [AddCommGroup G] := AddChar G Circle

/-- Twisted Riesz expectation, with the empty product giving a Fourier mean. -/
noncomputable def rieszMean (p : G → ℝ) (c : Ch G → ℂ) (t : Ch G) (F : Finset (Ch G)) : ℂ :=
  ∑ x, (p x : ℂ)*(t x : ℂ)*∏ g ∈ F, (1+(((c g*(g x : ℂ)).re : ℝ) : ℂ))

private theorem riesz_step (p : G → ℝ) (c : Ch G → ℂ) (t g : Ch G)
    (F : Finset (Ch G)) [DecidableEq (Ch G)] (hg : g∉F) :
    rieszMean p c t (insert g F) = rieszMean p c t F +
      (c g/2)*rieszMean p c (t+g) F +
      ((starRingEnd ℂ) (c g)/2)*rieszMean p c (t-g) F := by
  classical
  unfold rieszMean
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have iden : ((((c g*(g x : ℂ)).re : ℝ) : ℂ)) =
      (c g*(g x : ℂ) + (starRingEnd ℂ) (c g)*(starRingEnd ℂ) (g x : ℂ))/2 := by
    rw [← map_mul,Complex.add_conj]
    push_cast
    ring
  rw [prod_insert hg,iden,AddChar.add_apply,AddChar.sub_apply',Circle.coe_mul,
    div_eq_mul_inv (t x),Circle.coe_mul,Circle.coe_inv_eq_conj]
  ring

/-- All signed translates of t being Fourier-small bounds the twisted mean. -/
private theorem word_bound (p : G → ℝ) (c : Ch G → ℂ) (hc : ∀ g, ‖c g‖≤1)
    {ε : ℝ} (hε : 0≤ε) (F : Finset (Ch G)) (t : Ch G)
    (small : ∀ P⊆F, ∀ Q⊆F, ‖rieszMean p c (t+(∑ g ∈ P,g)-(∑ g ∈ Q,g)) ∅‖≤ε) :
    ‖rieszMean p c t F‖ ≤ (2:ℝ)^F.card*ε := by
  classical
  induction F using Finset.induction_on generalizing t with
  | empty => simpa using small ∅ (by simp) ∅ (by simp)
  | @insert g F hg ih =>
    have sub : F ⊆ insert g F := subset_insert g F
    have b0 := ih t (fun P hP Q hQ => small P (hP.trans sub) Q (hQ.trans sub))
    have bp := ih (t+g) (by
      intro P hP Q hQ
      have hn : g∉P := fun hp => hg (hP hp)
      have h := small (insert g P) (insert_subset_insert g hP) Q (hQ.trans sub)
      rw [sum_insert hn] at h
      simpa only [add_assoc] using h)
    have bm := ih (t-g) (by
      intro P hP Q hQ
      have hn : g∉Q := fun hq => hg (hQ hq)
      have h := small P (hP.trans sub) (insert g Q) (insert_subset_insert g hQ)
      rw [sum_insert hn] at h
      convert h using 3; abel)
    have hcoef : ‖c g/2‖ ≤ 1/2 := by rw [norm_div]; norm_num; linarith [hc g]
    have hconj : ‖(starRingEnd ℂ) (c g)/2‖ ≤ 1/2 := by simpa [norm_div] using hcoef
    have pos : 0 ≤ (2:ℝ)^F.card*ε := by positivity
    rw [riesz_step p c t g F hg,card_insert_of_notMem hg,pow_succ]
    have h₁ := norm_add_le (rieszMean p c t F) ((c g/2)*rieszMean p c (t+g) F)
    have h₂ := norm_add_le (rieszMean p c t F+(c g/2)*rieszMean p c (t+g) F)
      (((starRingEnd ℂ) (c g)/2)*rieszMean p c (t-g) F)
    simp only [norm_mul] at h₁ h₂
    linarith only [h₁,h₂,b0,mul_le_mul hcoef bp (norm_nonneg _) (by norm_num),
      mul_le_mul hconj bm (norm_nonneg _) (by norm_num)]

/-- A separated family has Riesz mean within (2^rank−1)ε of 1 when all
frequencies outside its exclusion neighborhood have Fourier mass at most ε. -/
theorem separated_riesz (p : G → ℝ) (hp : ∑ x, p x=1) (c : Ch G → ℂ)
    (hc : ∀ g, ‖c g‖≤1) {ε : ℝ} (hε : 0≤ε) (Ω : Set (Ch G))
    (small : ∀ t∉Ω, ‖rieszMean p c t ∅‖≤ε) (F : Finset (Ch G))
    (sep : separated Ω F) : ‖rieszMean p c 0 F-1‖ ≤ ((2:ℝ)^F.card-1)*ε := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [rieszMean, ← Complex.ofReal_sum,hp]
  | @insert g F hg ih =>
    have sub : F ⊆ insert g F := subset_insert g F
    have b0 := ih (fun P hP Q hQ => sep P (hP.trans sub) Q (hQ.trans sub))
    have nb (P : Finset (Ch G)) (hP : P⊆F) : g∉P := fun hp => hg (hP hp)
    have bp := word_bound p c hc hε F (0+g) (by
      intro P hP Q hQ
      apply small
      intro bad
      have eq := sep (insert g P) (insert_subset_insert g hP) Q (hQ.trans sub) (by
        simpa [sum_insert (nb P hP)] using bad)
      exact nb Q hQ (eq ▸ mem_insert_self g P))
    have bm := word_bound p c hc hε F (0-g) (by
      intro P hP Q hQ
      apply small
      intro bad
      have eq := sep P (hP.trans sub) (insert g Q) (insert_subset_insert g hQ) (by
        rw [sum_insert (nb Q hQ)]
        convert bad using 1; abel)
      exact nb P hP (eq.symm ▸ mem_insert_self g Q))
    have hcoef : ‖c g/2‖ ≤ 1/2 := by rw [norm_div]; norm_num; linarith [hc g]
    have hconj : ‖(starRingEnd ℂ) (c g)/2‖ ≤ 1/2 := by simpa [norm_div] using hcoef
    have iden (u v w : ℂ) : u+v+w-1 = (u-1+v)+w := by ring
    rw [riesz_step p c 0 g F hg,iden,card_insert_of_notMem hg,pow_succ]
    have h₁ := norm_add_le (rieszMean p c 0 F-1) ((c g/2)*rieszMean p c (0+g) F)
    have h₂ := norm_add_le (rieszMean p c 0 F-1+(c g/2)*rieszMean p c (0+g) F)
      (((starRingEnd ℂ) (c g)/2)*rieszMean p c (0-g) F)
    simp only [norm_mul] at h₁ h₂
    linarith only [h₁,h₂,b0,mul_le_mul hcoef bp (norm_nonneg _) (by norm_num),
      mul_le_mul hconj bm (norm_nonneg _) (by norm_num)]

end R3.Bohr
