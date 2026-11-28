import R3.LocalBoundaryAverage

/-! Sum a translated auxiliary convolution over a small envelope of doubled
midpoints. The resulting lower bound uses only the local density in that
envelope, with no ambient group-volume factor. -/

open scoped BigOperators
open Finset R3.Unbalancing R3.RichExtraction R3.LocalMomentTransfer R3.MidpointSeed
open R3.LocalizedMidpoint R3.FirstCompanionExtract
namespace R3.SparseSignedSeed
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def shift (h : G → ℝ) (t x : G) := h (x-t)

omit [DecidableEq G] in
theorem shifted_conv (h : G → ℝ) (t z : G) : conv (shift h t) h z = conv h h (z-t) := by
  have he := Equiv.sum_comp (Equiv.addRight t) (fun a => h (a-t)*h (z-a))
  simpa only [conv,shift,Equiv.coe_addRight,add_sub_cancel_right,
    show ∀y:G,z-(y+t)=z-t-y by intro y; abel] using he.symm

omit [DecidableEq G] in
theorem shifted_corr (h : G → ℝ) (t z : G) : autocorr (shift h t) z=autocorr h z := by
  have he := Equiv.sum_comp (Equiv.subRight t) (fun a => h a*h (a-z))
  change (∑ y,h (y-t)*h ((y-t)-z))=∑ y,h y*h (y-z) at he
  simpa only [autocorr,shift,
    show ∀y:G,y-z-t=y-t-z by intro y; abel] using he

omit [DecidableEq G] in
theorem shifted_comparison (h f : G → ℝ) (t : G) (p : ℕ) :
    (∑ z,conv h h (z-t)*(conv f f z)^p) ≤ ∑ d,autocorr h d*(autocorr f d)^p := by
  have k := mixed_moment_sq (shift h t) h f f p
  simp_rw [shifted_corr,shifted_conv] at k
  have hn := autocorr_moment h f p
  nlinarith only [k,hn,sq_nonneg
    ((∑ z,conv h h (z-t)*(conv f f z)^p)-(∑ d,autocorr h d*(autocorr f d)^p))]

omit [Fintype G] [AddCommGroup G] in
theorem law_not_mem {C : Finset G} {x : G} (h : x∉C) : law C x=0 := by simp [law,ind,h]

theorem sampler_mass {C : Finset G} (hc : C.Nonempty) :
    ∑ z,conv (law C) (law C) z=1 := by
  have hcn : (C.card:ℝ)≠0 := by exact_mod_cast hc.card_ne_zero
  have h : mass (law C)=1 := by
    simp only [mass,law,←sum_div,mass_ind,div_self hcn]
  change mass (conv _ _) = 1
  rw [mass_conv,h,one_mul]

theorem sampler_nonneg (C : Finset G) (z : G) : 0≤conv (law C) (law C) z := by
  apply sum_nonneg
  intro x _
  by_cases hx : x∈C <;> by_cases hy : z-x∈C <;> simp [law,ind,hx,hy]
  positivity

theorem envelope_mass {C P : Finset G} (hc : C.Nonempty) (z : G)
    (fit : ∀ a∈C,∀ b∈C,z-(a+b)∈P) :
    (∑ t∈P,conv (law C) (law C) (z-t))=1 := by
  have out (t : G) (ht : t∉P) : conv (law C) (law C) (z-t)=0 := by
    apply sum_eq_zero
    intro a _
    by_cases ha : a∈C
    · have hb : z-t-a∉C := by
        intro hb
        have h := fit a ha (z-t-a) hb
        exact ht (by simpa only [show z-(a+(z-t-a))=t by abel] using h)
      rw [law_not_mem hb,mul_zero]
    · rw [law_not_mem ha,zero_mul]
  calc
    _ = ∑ t,conv (law C) (law C) (z-t) := sum_subset (subset_univ _) (fun t _ ht => out t ht)
    _ = ∑ t,conv (law C) (law C) t := Equiv.sum_comp (Equiv.subLeft z) _
    _ = 1 := sampler_mass hc

theorem window_signed {A E T C P : Finset G}
    (hA : A.Nonempty) (hE : E.Nonempty) (hf : ThreeAPFree (A : Set G))
    (hT : T⊆A) (hC : C.Nonempty) (large : 2*(E.card:ℝ)≤(A.card:ℝ)^2)
    (cover : ∀ a∈T,∀ x∈A,a+a-x∈E)
    (fit : ∀ a∈T,∀ u∈C,∀ v∈C,a+a-(u+v)∈P) (m : ℕ) :
    (T.card:ℝ)*(1/2:ℝ)^(2*m) ≤ (P.card:ℝ)*
      ∑ d,autocorr (law C) d*(autocorr (localBalanced A E) d)^(2*m) := by
  classical
  let H := doubles T
  let h := law C
  let f := localBalanced A E
  let F := fun z => (conv f f z)^(2*m)
  have hfT : ThreeAPFree (T : Set G) := fun _ hx _ hy _ hz eq => hf (hT hx) (hT hy) (hT hz) eq
  have hh (z : G) (hz : z∈H) : (1/2:ℝ)^(2*m)≤F z := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have hoy := hole_at hA hE hf large (hT ha) (cover a ha)
    change (1/2:ℝ)^(2*m)≤(conv f f (a+a))^(2*m)
    rw [←(even_two_mul m).pow_abs (conv f f (a+a))]
    apply pow_le_pow_left₀ (by norm_num)
    change conv f f (a+a) ≤ -(1/2:ℝ) at hoy
    rw [abs_of_nonpos (by linarith : conv f f (a+a) ≤ 0)]
    linarith
  have env (z : G) (hz : z∈H) : (∑ t∈P,conv h h (z-t))=1 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact envelope_mass hC _ (fit a ha)
  calc
    _ = ∑ z∈H,(1/2:ℝ)^(2*m) := by simp [H,card_doubles hfT]
    _ ≤ ∑ z∈H,F z := sum_le_sum hh
    _ = ∑ z∈H,∑ t∈P,conv h h (z-t)*F z := by
      apply sum_congr rfl
      intro z hz
      rw [←sum_mul,env z hz,one_mul]
    _ = ∑ t∈P,∑ z∈H,conv h h (z-t)*F z := sum_comm
    _ ≤ ∑ t∈P,∑ z,conv h h (z-t)*F z := sum_le_sum (fun t _ =>
      sum_le_univ_sum_of_nonneg (fun z => mul_nonneg (sampler_nonneg C _)
        ((even_two_mul m).pow_nonneg _)))
    _ ≤ ∑ _t∈P,∑ d,autocorr h d*(autocorr f d)^(2*m) :=
      sum_le_sum (fun t _ => shifted_comparison h f t (2*m))
    _ = _ := by simp only [sum_const,nsmul_eq_mul,h,f]

end R3.SparseSignedSeed
