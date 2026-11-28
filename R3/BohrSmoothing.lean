import R3.BohrRiesz

/-! The actual smoothing law used to pass from local separation of
frequencies to Riesz-product dissociation relative to a Bohr window. -/

open scoped BigOperators
open Finset
namespace R3.Bohr
variable {G Γ : Type*} [AddCommGroup G] [Fintype G] [Fintype Γ] {N : ℕ}

noncomputable def uniform (W : Finset G) (x : G) : ℝ := by
  classical exact if x∈W then (W.card : ℝ)⁻¹ else 0

noncomputable def coeff (p : G → ℝ) (t : Ch G) : ℂ := ∑ x, (p x : ℂ)*(t x : ℂ)

noncomputable def smooth (T : Finset G) (p : G → ℝ) (x : G) : ℝ :=
  (∑ h∈T, p (x-h))/(T.card : ℝ)

noncomputable def smoothIter (T : Finset G) : ℕ → (G → ℝ) → G → ℝ
  | 0, p => p
  | j+1, p => smooth T (smoothIter T j p)

@[simp] theorem coeff_zero (p : G → ℝ) : coeff p 0 = (∑ x,p x : ℝ) := by
  simp [coeff]

theorem coeff_uniform (T : Finset G) (t : Ch G) :
    coeff (uniform T) t = (∑ h∈T,(t h:ℂ))/(T.card : ℂ) := by
  classical
  unfold coeff
  have term (x : G) : (uniform T x : ℂ)*(t x : ℂ) =
      if x∈T then (t x : ℂ)/(T.card : ℂ) else 0 := by
    by_cases hx : x ∈ T <;> simp [uniform,hx,div_eq_mul_inv,mul_comm]
  simp_rw [term]
  simp [←sum_div]

omit [AddCommGroup G] in
theorem uniform_mass (T : Finset G) (ht : T.Nonempty) : ∑ x,uniform T x=1 := by
  classical
  have h : (T.card:ℝ)≠0 := by exact_mod_cast ht.card_ne_zero
  simp [uniform,h]

theorem coeff_uniform_norm_le (T : Finset G) (t : Ch G) : ‖coeff (uniform T) t‖≤1 := by
  classical
  rw [coeff_uniform,norm_div,Complex.norm_natCast]
  by_cases h : T.card=0
  · simp [h]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    simpa using norm_sum_le T (fun x => (t x:ℂ))

theorem coeff_smooth (T : Finset G) (p : G → ℝ) (t : Ch G) :
    coeff (smooth T p) t = coeff p t*coeff (uniform T) t := by
  classical
  rw [coeff_uniform,mul_div_assoc']
  unfold coeff smooth
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,div_mul_eq_mul_div,
    ←sum_div, sum_mul]
  rw [Finset.sum_comm]
  congr 1
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro h _
  calc
    (∑ x, (p (x-h) : ℂ)*(t x:ℂ)) = ∑ z, (p z:ℂ)*(t (z+h):ℂ) := by
      symm
      apply Fintype.sum_equiv (Equiv.addRight h)
      intro z
      simp
    _ = _ := by simp [t.map_add_eq_mul,← mul_assoc,← sum_mul]

theorem coeff_iter (T : Finset G) (p : G → ℝ) (t : Ch G) (j : ℕ) :
    coeff (smoothIter T j p) t = coeff p t * (coeff (uniform T) t)^j := by
  induction j with
  | zero => simp [smoothIter]
  | succ j ih => simp only [smoothIter,coeff_smooth,ih,pow_succ,mul_assoc]

omit [Fintype G] in
theorem smoothIter_nonnegative (T : Finset G) (p : G → ℝ) (hp : ∀ x,0≤p x) (j : ℕ) :
    ∀ x, 0≤smoothIter T j p x := by
  induction j with
  | zero => exact hp
  | succ j ih => intro x; exact div_nonneg (sum_nonneg (fun h _ => ih _)) (by positivity)

theorem smoothIter_uniform_mass (T W : Finset G) (hT : T.Nonempty) (hW : W.Nonempty) (j : ℕ) :
    ∑ x,smoothIter T j (uniform W) x =1 := by
  have h := coeff_iter T (uniform W) 0 j
  simpa only [coeff_zero,uniform_mass _ hT,uniform_mass _ hW,Complex.ofReal_one,one_pow,one_mul,
    Complex.ofReal_eq_one] using h

/-- The smoothed outer uniform law is exactly flat on the starting
window, since every subtraction stays inside the expanded outer window. -/
theorem iter_uniform_on_window (χ : Γ → G →+ ZMod N) (u R : Γ → ℕ) (j : ℕ) {x : G}
    (hx : x ∈ window χ R) :
    smoothIter (window χ u) j (uniform (window χ (fun i => R i+j*u i))) x =
      ((window χ (fun i => R i+j*u i)).card:ℝ)⁻¹ := by
  classical
  induction j generalizing R x with
  | zero => simp only [smoothIter,Nat.zero_mul,Nat.add_zero,uniform,ite_eq_left hx]
  | succ j ih =>
    let T := window χ u
    have hT : (T.card:ℝ)≠0 := by exact_mod_cast (card_ne_zero.mpr ⟨0,zero_mem χ u⟩)
    let R' (i : Γ) := R i+u i
    have eqw : (fun i => R i+(j+1)*u i)=(fun i => R' i+j*u i) := by
      funext i; dsimp [R']; ring
    change (∑ h∈T, smoothIter T j (uniform (window χ _)) (x-h))/(T.card:ℝ) = _
    rw [eqw]
    have e (h : G) (hh : h∈T) := ih R' (sub_mem hx hh)
    rw [sum_congr rfl e]
    simp [hT]

/-- The smoothed Riesz product has quantitatively small error. The
neighborhood is the actual half-spectrum of the underlying uniform step. -/
theorem half_spectrum_riesz (T W : Finset G) (hT : T.Nonempty) (hW : W.Nonempty)
    (j : ℕ) (c : Ch G → ℂ) (hc : ∀ g, ‖c g‖≤1) (F : Finset (Ch G))
    (sep : separated {t | 1/2 ≤ ‖coeff (uniform T) t‖} F) :
    ‖rieszMean (smoothIter T j (uniform W)) c 0 F-1‖ ≤ ((2:ℝ)^F.card-1)*(1/2)^j := by
  apply separated_riesz _ (smoothIter_uniform_mass T W hT hW j) c hc
    (by positivity) _ _ F sep
  intro t ht
  change ¬1/2≤‖coeff (uniform T) t‖ at ht
  have iden : rieszMean (smoothIter T j (uniform W)) c t ∅ =
      coeff (smoothIter T j (uniform W)) t := by simp [rieszMean,coeff]
  rw [iden,coeff_iter,norm_mul,norm_pow]
  exact (mul_le_mul (coeff_uniform_norm_le W t)
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge ht) _) (by positivity)
    zero_le_one).trans_eq (one_mul _)

end R3.Bohr
