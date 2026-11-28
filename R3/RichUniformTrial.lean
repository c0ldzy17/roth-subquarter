import R3.UniformRichLens
import R3.RichOrders

/-! The rich call can use two uniform input sets. Its replacement receiver
has the support, cardinality and hit needed for the subsequent sampler. -/
open Finset
open scoped BigOperators Pointwise
namespace R3.UniformRichLens
open RichExtraction
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Normalized outer lens support is contained in the original support. -/
theorem right_subset (k : ℕ) (B : G → ℝ) (v : Fin k → G) (hb : ∀ z, 0 ≤ B z) :
    supp (RichExtraction.normalize (rightLens B v)) ⊆ supp B := by
  intro z hz
  have h : 0 < RichExtraction.normalize (rightLens B v) z := (mem_filter.mp hz).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra! bad
  have eq := le_antisymm bad (hb z)
  simp [RichExtraction.normalize, rightLens,eq] at h

/-- The raw vector costs from terminal sifting give the literal uniform
sets, including an enlargement bound on the selected receiver. -/
theorem inputs_of_vector (k : ℕ) (T N D F : Finset G) (B : G → ℝ) {Z U : ℝ}
    (hZ : 0 < Z) (hU : 0 < U) (hb : ∀ z, 0 ≤ B z) (cap : ∀ z, B z ≤ U)
    (cover : ∀ z d, 0 < B z → d ∈ D → z+d ∈ N)
    (v : Fin k → G) (hv : 0 < lensWeight (mask T) B Z v)
    (test : 1/4 ≤ hit F (conv (RichExtraction.normalize (leftLens (mask T) v))
      (RichExtraction.normalize (rightLens B v))))
    (c1 : 1/mass (leftLens (mask T) v) ≤ 16*(1/Z))
    (c2 : mass (rightLens (mask N) v)*U^(k+1)/mass (rightLens B v) ≤
      16*((T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z)) :
    ∃ X Y : Finset G, X.Nonempty ∧ Y.Nonempty ∧ X ⊆ T ∧ Y ⊆ supp B ∧
      1/(X.card:ℝ) ≤ 16*(1/Z) ∧
      ((Y+D).card:ℝ)/Y.card ≤ 256*((T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z) ∧
      3/16 ≤ hit F (conv (Bohr.uniform X) (Bohr.uniform Y)) := by
  classical
  obtain ⟨hl,hr⟩ := positive_lens_masses k (mask T) B (mask_nonneg T) hb Z hZ v hv
  let X := intersection T v
  let b := RichExtraction.normalize (rightLens B v)
  let u := U^(k+1)/mass (rightLens B v)
  have ub : 0 < u := div_pos (pow_pos hU _) hr
  have ccap : ∀ z, b z ≤ u := normalized_right_cap k B hb U cap v
  rw [left_indicator,mass_mask] at c1 hl
  have live : X.Nonempty := card_pos.mp (by exact_mod_cast hl)
  have mark : 1/4 ≤ hit F (conv (Bohr.uniform X) b) := by
    simpa only [left_uniform] using test
  obtain ⟨Y,hy,subset,cp,_,hh⟩ := select_receiver F (Bohr.uniform X) b
    (uniform_nonnegative _) (mass_uniform X live) (norm_nonneg (rightLens_nonneg hb v))
    (normalize_mass hr) ccap mark
  refine ⟨X,Y,live,hy,filter_subset ..,subset.trans (right_subset k B v hb),c1,?_,hh⟩
  let E := univ.filter (fun z => ∃ d ∈ D, 0 < b (z-d))
  have sub : Y+D ⊆ E := by
    intro z hz
    obtain ⟨y,hy,d,hd,rfl⟩ := mem_add.mp hz
    exact mem_filter.mpr ⟨mem_univ _,d,hd,by simpa using (mem_filter.mp (subset hy)).2⟩
  have ce : ((Y+D).card:ℝ) ≤ (E.card:ℝ) := by exact_mod_cast card_le_card sub
  have cen : (E.card:ℝ) ≤ mass (rightLens (mask N) v) :=
    enlarged_support k B hb D N cover v
  have outer : ((Y+D).card:ℝ)*u ≤ 16*((T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z) :=
    (mul_le_mul_of_nonneg_right (ce.trans cen) ub.le).trans (by simpa only [u,mul_div_assoc'] using c2)
  have yp : 0 < (Y.card:ℝ) := by exact_mod_cast hy.card_pos
  apply (div_le_iff₀ yp).mpr
  have cost := mul_le_mul_of_nonneg_left cp (Nat.cast_nonneg (Y+D).card : (0:ℝ) ≤ _)
  have oo := mul_le_mul_of_nonneg_right outer yp.le
  nlinarith only [cost,oo]

/-- Uniform fixed-hit sampler on the exact high-bin mark.  The vector
parameters have disappeared; its rank, location and geometry are carried
by the predicate on the output kernel. -/
def Trial (T N D F : Finset G) (B : G → ℝ) (k : ℕ) (Z U : ℝ)
    (window : (G → ℝ) → Prop) : Prop :=
  ∀ X Y : Finset G, X.Nonempty → Y.Nonempty → X ⊆ T → Y ⊆ supp B →
    1/(X.card:ℝ) ≤ 16*(1/Z) →
    ((Y+D).card:ℝ)/Y.card ≤ 256*((T.card:ℝ)*((N.card:ℝ)^(k+1)*U^(k+1))/Z) →
    3/16 ≤ hit F (conv (Bohr.uniform X) (Bohr.uniform Y)) →
    ∃ K ω : G → ℝ, window K ∧ (∀ z, 0 ≤ K z) ∧ mass K = 1 ∧ reflect K=K ∧
      (∀ z, 0 ≤ ω z) ∧ mass ω=1 ∧
      1/8 ≤ hit F (conv (conv (Bohr.uniform X) (conv (Bohr.uniform Y) ω)) K)

private theorem uniform_cap (X : Finset G) (x : G) : Bohr.uniform X x ≤ 1/(X.card:ℝ) := by
  classical
  by_cases hx : x ∈ X <;> simp [Bohr.uniform,hx,one_div]

/-- Extract the same terminal large set after replacing the right lens.
Only the uniform left intersection has to remain inside the smoothed law. -/
theorem terminal_of_trial (k : ℕ) (T N D : Finset G) (B : G → ℝ)
    (hT : T.Nonempty) (hN : N.Nonempty) (hb : ∀ z, 0 ≤ B z) (bm : mass B = 1)
    {Z U t : ℝ} (hZ : 0 < Z) (hU : 0 < U) (ht : 0 ≤ t)
    (hpart : Z = ∑ z, (conv (mask T) B z)^(k+1)) (htail : (T.card:ℝ)*t^k ≤ Z/2)
    (cap : ∀ z, B z ≤ U) (cover : ∀ z d, 0 < B z → d ∈ D → z+d ∈ N)
    (window : (G → ℝ) → Prop)
    (sampler : Trial T N D (univ.filter (fun z => t ≤ conv (mask T) B z)) B k Z U window) :
    ∃ K : G → ℝ, window K ∧ (∀ z, 0 ≤ K z) ∧ mass K=1 ∧ reflect K=K ∧
      Z*t/256 ≤ ((univ.filter (fun z => t/16 ≤ conv (mask T) K z)).card : ℝ) := by
  classical
  let F := univ.filter (fun z => t ≤ conv (mask T) B z)
  have tail : mass (conv (mask T) B)*t^k ≤ (∑ z, (conv (mask T) B z)^(k+1))/2 := by
    rw [mass_conv,bm,mul_one,mass_mask,← hpart]
    exact htail
  have hh := high_level k (conv (mask T) B) (conv_nonneg (mask_nonneg T) hb) t ht tail
  rw [← hpart,←Finset.sum_filter] at hh
  have hF : 1/2 ≤ ∑ z ∈ F, (conv (mask T) B z)^(k+1)/Z := by
    rw [←Finset.sum_div]
    exact (le_div_iff₀ hZ).mpr (by dsimp [F]; linarith)
  obtain ⟨v,hv,hvhit,c1,c2⟩ := rich_vector k T N F B hb bm 1 U Z
    (by norm_num) hU hZ hT hN hpart hF
  obtain ⟨X,Y,hX,hY,xT,yB,cx,cy,test⟩ := inputs_of_vector k T N D F B hZ hU hb cap cover v
    hv hvhit c1 c2
  obtain ⟨K,ω,hK,k0,km,ks,o0,om,path⟩ := sampler X Y hX hY xT yB cx cy test
  let H := conv (Bohr.uniform Y) ω
  let P := conv (Bohr.uniform X) H
  have h0 := conv_nonneg (uniform_nonnegative Y) o0
  have hm : mass H = 1 := by dsimp [H]; rw [mass_conv,mass_uniform Y hY,om,one_mul]
  have pm : mass P = 1 := by dsimp only [P]; rw [mass_conv,mass_uniform X hX,hm,one_mul]
  have xp : 0 < (X.card:ℝ) := by exact_mod_cast hX.card_pos
  have res := smoothed_large_test (mask T) B P K F (mask_nonneg T) hb
    (conv_nonneg (uniform_nonnegative X) h0) k0 bm pm km ks
    1 (1/(X.card:ℝ)) 1 t (by norm_num) (by positivity) (by norm_num) ht
    (cap_conv (Bohr.uniform X) H _ (uniform_cap X) h0 hm) (fun x => by simpa using mask_le_one T x)
    (fun x hx => by simpa using (mem_filter.mp hx).2) path
  simp only [one_mul,mul_one] at res
  have xs : Z/16 ≤ (X.card:ℝ) := by
    rw [div_le_iff₀ xp] at cx
    field_simp [hZ.ne'] at cx
    linarith
  let R : ℝ := ((univ.filter (fun x => t/16 ≤ conv (mask T) K x)).card:ℝ)
  change t/16 ≤ R*(1/(X.card:ℝ)) at res
  rw [←div_eq_mul_one_div,le_div_iff₀ xp] at res
  exact ⟨K,hK,k0,km,ks,by change Z*t/256 ≤ R; nlinarith [mul_le_mul_of_nonneg_right xs ht]⟩

end R3.UniformRichLens
