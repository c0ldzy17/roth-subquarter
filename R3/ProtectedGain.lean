import R3.HalfProtected
import R3.PhysicalIteration

/-! If a local approximation holds for every displacement in an ordinary
Bohr window, protected refinement preserves its whole measured gain. -/

open Finset
namespace R3.DensePhysical
open PhysicalChart (Frame State GainOn)
open RichExtraction (conv)

/-- A lower bound uniform in the displacement survives replacing the uniform
law by that of any nonempty subset. -/
theorem average_subset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A p : G → ℝ) {U V : Finset G} (hU : U.Nonempty) (hUV : U ⊆ V)
    {g W : ℝ} (z : G) (hit : ∀ b ∈ V, g ≤ W*conv A p (z-b)) :
    g ≤ W*conv (conv A (Bohr.uniform U)) p z := by
  classical
  rw [RichExtraction.conv_comm A, RichExtraction.conv_assoc]
  calc
    g = ∑ b : G, Bohr.uniform U b*g := by
      rw [← sum_mul, Bohr.uniform_mass U hU, one_mul]
    _ ≤ ∑ b : G, Bohr.uniform U b*(W*conv A p (z-b)) := by
      apply sum_le_sum
      intro b _
      by_cases hb : b ∈ U
      · apply mul_le_mul_of_nonneg_left (hit b (hUV hb))
        simp [Bohr.uniform, hb]
      · simp [Bohr.uniform, hb]
    _ = _ := by
      unfold RichExtraction.conv
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      ring

/-- The density witness is the same g, with unchanged rank cost. The one
extra log-radius charge required from the parent is exactly log 2. -/
theorem protected_gain_of_pointwise {n : ℕ} [NeZero n] (s : State n) (B : Frame n)
    (p : ZMod n → ℝ) (z : ZMod n) {C γ ε g : ℝ}
    (hp : ∀ x, 0≤p x) (hm : RichExtraction.mass p=1) (hg : 0<g)
    (hγ : γ ≤ Real.log g)
    (hit : ∀ b ∈ B.window, g ≤ (s.frame.window.card:ℝ)*conv (Bohr.uniform s.A) p (z-b))
    (rank : (B.rank:ℝ)-s.frame.rank ≤ C*(2+s.profile.deficit)^(2+3*(ε/20))*Real.log g)
    (width : B.logWidth+Real.log 2 ≤
        s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2) :
    ∃ V : Frame n, Protected V ∧ GainOn s V C γ ε := by
  obtain ⟨V, hRank, incl, hRadius, hv⟩ := exists_half_radius_protected B
  refine ⟨V, hv, p,z,g,hp,hm,hg,hγ, average_subset _ _ V.window_nonempty incl z hit,
    by simpa [hRank] using rank, ?_⟩
  have widthEq : V.logWidth = B.logWidth+Real.log 2 := by
    unfold Frame.logWidth
    rw [hRank,hRadius,div_div_eq_mul_div]
    have eq : ((2+(B.rank:ℝ))*2)/B.radius = ((2+(B.rank:ℝ))/B.radius)*2 := by ring
    rw [eq, Real.log_mul (by have := B.radius_pos; positivity) (by norm_num)]
  exact widthEq.trans_le width

end R3.DensePhysical
