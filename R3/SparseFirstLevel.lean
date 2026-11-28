import R3.SparseStackSeed
import R3.PaidSeedGeometry
import R3.LocalMomentLevels

/-! The actual initial exit on a fine physical state and the first
moderate-versus-high decision on its concrete convolution. -/

open scoped BigOperators
open Finset R3.PhysicalChart R3.CyclicExtremizer R3.TwoWindowCenter R3.FinePhysicalShell
open R3.SeedGeometry R3.PaidSeedGeometry R3.RichExtraction
namespace R3.SparseFirstLevel

variable {N : ℕ}

structure Entry (s : State (2*N+1)) where
  seed : DenseSeed s
  I : Finset (ZMod (2*N+1))
  live : I.Nonempty
  inside : I⊆seed.layout.sample.window
  cost : Real.log ((seed.layout.sample.window.card:ℝ)/I.card)≤128*(2+s.profile.deficit)^2
  energy : 17/16≤(seed.layout.wide.out.window.card:ℝ)*∑ z,
    (conv (RichExtraction.normalize (mask (restrictAt s.A seed.layout.wide.out.window seed.center)))
      (RichExtraction.normalize (mask I)) z)^2

theorem initial_entry (s : State (2*N+1)) (f : Fine s.frame) {C γ ε : ℝ}
    (hc : 200≤C) (hg : γ≤Real.log (1+1/16384:ℝ)) :
    Many s 50 ∨ (∃ V,Fine V ∧ GainOn s V C γ ε) ∨ Nonempty (Entry s) := by
  rcases initial_physical_geometry s f hc hg with endp | inc | hd
  · exact Or.inl endp
  · exact Or.inr (Or.inl inc)
  · obtain ⟨d⟩ := hd
    obtain ⟨I,hn,hsub,cost,p⟩ := SparseStackSeed.companion_at_center d.layout d.center
      d.wideDens d.midDens d.large
    exact Or.inr (Or.inr ⟨⟨d,I,hn,hsub,cost,p⟩⟩)

noncomputable def Entry.source {s : State (2*N+1)} (e : Entry s) :=
  RichExtraction.normalize (mask (restrictAt s.A e.seed.layout.wide.out.window e.seed.center))

noncomputable def Entry.aux {s : State (2*N+1)} (e : Entry s) := RichExtraction.normalize (mask e.I)

noncomputable def Entry.W {s : State (2*N+1)} (e : Entry s) : ℝ := e.seed.layout.wide.out.window.card
noncomputable def Entry.response {s : State (2*N+1)} (e : Entry s) (x : ZMod (2*N+1)) := e.W*conv e.source e.aux x

private theorem norm_cap {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (A : Finset G) (x : G) :
    RichExtraction.normalize (mask A) x≤1/(A.card:ℝ) := by
  rw [RichExtraction.normalize,mass_mask]
  by_cases hx : x∈A <;> simp [mask,hx]

theorem Entry.select {s : State (2*N+1)} (e : Entry s) (u : ℝ) :
    (∃ H : Finset (ZMod (2*N+1)), H.Nonempty ∧
      (∀ x∈H, Real.exp (Real.log (17/16:ℝ)/2)≤e.response x) ∧
      (1/128:ℝ)*Real.exp (Real.log (17/16:ℝ)-u)≤hit H (conv e.source e.aux)) ∨
    ∃ (j : ℕ) (T : Finset (ZMod (2*N+1))), T.Nonempty ∧ u-1<(j:ℝ) ∧
      (j:ℝ)≤Real.log (2/s.density) ∧
      (∀ x∈T,Real.exp (j:ℝ)≤e.response x ∧ e.response x≤Real.exp ((j:ℝ)+1)) ∧
      (j:ℝ)≤Real.log (e.W / T.card) ∧
      Real.log (e.W / T.card)≤2*((j:ℝ)+1)-Real.log (17/16:ℝ)+
        2*Real.log (1+(j:ℝ))-Real.log (1/256:ℝ) := by
  let A := restrictAt s.A e.seed.layout.wide.out.window e.seed.center
  have hW : 0<e.W := Nat.cast_pos.mpr e.seed.layout.wide.out.window_nonempty.card_pos
  have a := s.density_pos
  have ret := (le_div_iff₀ hW).mp e.seed.wideDens
  change (1-1/4096:ℝ)*s.density*e.W≤(A.card:ℝ) at ret
  have half : (s.density/2)*e.W≤A.card := by nlinarith [mul_pos a hW]
  have hAc : 0<(A.card:ℝ) := (mul_pos (by positivity) hW).trans_le half
  have hI : 0<(e.I.card:ℝ) := Nat.cast_pos.mpr e.live.card_pos
  have pa : mass e.source=1 := normalize_mass (by rw [mass_mask]; exact hAc)
  have pi : mass e.aux=1 := normalize_mass (by rw [mass_mask]; exact hI)
  have hi0 := norm_nonneg (mask_nonneg e.I)
  have fa : mass (conv e.source e.aux)=1 := by rw [mass_conv,pa,pi,one_mul]
  have raw : ∑ x,e.response x=e.W := by
    simp only [Entry.response,←mul_sum]
    change e.W*mass (conv e.source e.aux)=e.W
    rw [fa,mul_one]
  have fn (x : _) : 0≤e.response x := mul_nonneg hW.le
    (conv_nonneg (norm_nonneg (mask_nonneg A)) hi0 x)
  have cap (x : _) : e.response x≤Real.exp (Real.log (2/s.density)) := by
    rw [Real.exp_log (by positivity)]
    have k := mul_le_mul_of_nonneg_left (cap_conv e.source e.aux (1/(A.card:ℝ))
      (norm_cap A) hi0 pi x) hW.le
    apply k.trans
    apply (le_div_iff₀ a).mpr
    have goal' := (div_le_iff₀ hAc).mpr (by linarith only [half] : e.W*s.density≤2*(A.card:ℝ))
    convert goal' using 1
    ring
  let l := Real.log (17/16:ℝ)
  have hl : 0<l := Real.log_pos (by norm_num)
  have eq : Real.exp l=17/16 := Real.exp_log (by norm_num)
  have reserve : 2*(1/128:ℝ)*Real.exp ((2-1)*l)+Real.exp ((2-1)*(l/2))≤Real.exp ((2-1)*l) := by
    norm_num only [show (2:ℝ)-1=1 by norm_num,one_mul]
    rw [eq]
    have root : (Real.exp (l/2))^2=17/16 := by
      rw [sq,←Real.exp_add,show l/2+l/2=l by ring,eq]
    nlinarith only [root,Real.exp_pos (l/2)]
  have em : e.W*Real.exp ((2-1)*l)≤∑ x,(e.response x)^(2:ℝ) := by
    norm_num only [show (2:ℝ)-1=1 by norm_num,one_mul,Real.rpow_two,eq]
    have ek := mul_le_mul_of_nonneg_left e.energy hW.le
    change e.W*(17/16:ℝ)≤e.W*(e.W*∑ z,(conv e.source e.aux z)^2) at ek
    simp only [Entry.response,mul_pow,←mul_sum]
    convert ek using 1
    ring
  rcases LocalMomentLevels.split e.response hW (by norm_num : (1:ℝ)<2) hl
    (by norm_num : (0:ℝ)<1/128) reserve fn raw cap em with ⟨H,live,lo,mark⟩ | ⟨j,T,live,ju,jk,bin,bl,bu⟩
  · left
    refine ⟨H,live,lo,?_⟩
    norm_num only [show (2:ℝ)-1=1 by norm_num,one_mul] at mark
    simp only [Entry.response,←mul_sum] at mark
    exact (mul_le_mul_iff_of_pos_left hW).mp (by simpa only [l,hit,mul_assoc] using mark)
  · right
    refine ⟨j,T,live,ju,jk,bin,bl,?_⟩
    norm_num only [show (2:ℝ)-1=1 by norm_num,one_mul,show (1/128:ℝ)/2=1/256 by norm_num] at bu
    exact bu

end R3.SparseFirstLevel
