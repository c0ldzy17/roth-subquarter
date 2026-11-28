import R3.ProtectedGain

open Finset
namespace R3.DensePhysical
open RichExtraction (conv reflect)

theorem reflect_test {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (u η : G → ℝ) (F : Finset G) (b : G) :
    conv u (conv η (reflect (Bohr.uniform F))) (-b) =
      (F.card:ℝ)⁻¹ * ∑ y ∈ F, conv u η (y-b) := by
  classical
  rw [← RichExtraction.conv_assoc, RichExtraction.conv_comm (conv u η)]
  unfold RichExtraction.conv
  rw [← Equiv.sum_comp (Equiv.neg G) (fun x => reflect (Bohr.uniform F) x * (∑ z : G, u z*η ((-b-x)-z)))]
  simp [reflect, Bohr.uniform, Finset.mul_sum, sub_eq_add_neg, add_comm,
    add_assoc, ite_mul]

/-- A translated hitting bound on the raw Bohr window is enough to supply the
precise protected physical gain. The companion law and bin cardinality are
the original ones. -/
theorem protected_gain_of_test {n : ℕ} [NeZero n] (s : PhysicalChart.State n)
    (B : PhysicalChart.Frame n) (η : ZMod n → ℝ) (F : Finset (ZMod n))
    (hF : F.Nonempty) (hη : ∀ x, 0 ≤ η x) (hm : RichExtraction.mass η = 1)
    {C γ ε g : ℝ} (hg : 0<g) (hγ : γ ≤ Real.log g)
    (hit : ∀ b ∈ B.window, g*F.card ≤ (s.frame.window.card:ℝ)*
      ∑ y ∈ F, conv (Bohr.uniform s.A) η (y-b))
    (rank : (B.rank:ℝ)-s.frame.rank ≤ C*(2+s.profile.deficit)^(2+3*(ε/20))*Real.log g)
    (width : B.logWidth+Real.log 2 ≤
        s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2) :
    ∃ V : PhysicalChart.Frame n, Protected V ∧ PhysicalChart.GainOn s V C γ ε := by
  let p := conv η (reflect (Bohr.uniform F))
  have pos (x : ZMod n) : 0 ≤ p x := by
    apply RichExtraction.conv_nonneg hη
    intro y
    simp [reflect, Bohr.uniform]
    positivity
  have mass : RichExtraction.mass p = 1 := by
    rw [show p = conv η (reflect (Bohr.uniform F)) from rfl, RichExtraction.mass_conv,
      hm, one_mul, RichExtraction.mass_reflect]
    exact Bohr.uniform_mass F hF
  apply protected_gain_of_pointwise s B p 0 pos mass hg hγ _ rank width
  intro b hb
  rw [zero_sub, show p = conv η (reflect (Bohr.uniform F)) from rfl, reflect_test]
  have card : (0:ℝ)<F.card := by exact_mod_cast hF.card_pos
  have bound := (le_div_iff₀ card).2 (hit b hb)
  simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using bound

end R3.DensePhysical
