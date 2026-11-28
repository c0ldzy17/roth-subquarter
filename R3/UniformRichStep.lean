import R3.RichUniformTrial
import R3.RichLocalStep

/-! Apply the two-uniform-input rich call to the actual real-order rich
hypothesis and then to the physical seed and arithmetic parent. -/
open Finset
open scoped BigOperators Pointwise
namespace R3.UniformRichLens
open RichExtraction RichRestart RichOrders
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def mark (T : Finset G) (B : G → ℝ) (k : ℕ) (W : ℝ) : Finset G :=
  univ.filter (fun z => level k T B W ≤ conv (mask T) B z)

/-- A real rich condition produces all restart data from a sampler required
only on fixed-hit *uniform* pairs of controlled size. -/
theorem rich_from_uniform (source prior aux B : G → ℝ) (T N D : Finset G)
    {W q j g U : ℝ} (hq : 1 < q) (hW : 0 < W) (hT : T.Nonempty) (hN : N.Nonempty)
    (hU : 0 < U) (hs : ∀ z, 0 ≤ source z) (hp : ∀ z, 0 ≤ prior z)
    (ha : ∀ z, 0 ≤ aux z) (hB : ∀ z, 0 ≤ B z)
    (mp : mass prior=1) (ma : mass aux=1) (mB : mass B=1)
    (capB : ∀ z, B z ≤ U) (cover : ∀ z d, 0<B z → d∈D → z+d∈N)
    (bin : ∀ z ∈ T, Real.exp j ≤ W*conv (conv source prior) aux z)
    (rich : Real.log (W/(T.card:ℝ))-j+g ≤ MixedMoment.energy W q (conv (normalize (mask T)) B))
    (window : (G → ℝ) → Prop)
    (sampler : Trial T N D (mark T B (degree q) W) B (degree q) (partition (degree q) T B) U window) :
    ∃ K : G → ℝ, window K ∧ (∀ z, 0 ≤ K z) ∧ mass K=1 ∧ reflect K=K ∧
      Restart source prior aux K W j g (Real.log (W/(T.card:ℝ))) (degree q) := by
  let k := degree q
  let Z := partition k T B
  let A := MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B)
  let t := level k T B W
  have zp : 0 < Z := partition_pos k T B hT hB mB
  have mt : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  let M := Z*W^k/(T.card:ℝ)^(k+1)
  have Aeq : A=Real.log M/(k:ℝ) := integer_energy k T B hW
  have tail : (T.card:ℝ)*t^k ≤ Z/2 := by
    change (T.card:ℝ)*((T.card:ℝ)*Real.exp A/(2*W))^k ≤ Z/2
    rw [Aeq]
    exact canonical_tail k (degree_pos hq) mt hW zp (show M=_ from rfl)
  obtain ⟨K,hk,hk0,hm,hsym,raw⟩ := terminal_of_trial k T N D B hT hN hB mB
    zp hU (show 0≤t by dsimp [t,level]; positivity) rfl tail capB cover window sampler
  have norm : ∑ z, conv (normalize (mask T)) B z = 1 := by
    change mass (conv (normalize (mask T)) B)=1
    rw [mass_conv,normalize_mass (by rwa [mass_mask]),mB,one_mul]
  have rounded : Real.log (W/(T.card:ℝ))-j+g ≤ A :=
    rich.trans (energy_mono _ (conv_nonneg (norm_nonneg (mask_nonneg T)) hB) norm hW hq
      (degree_covers q))
  have cardT : (T.card:ℝ)=W*Real.exp (-Real.log (W/(T.card:ℝ))) := by
    rw [Real.exp_neg,Real.exp_log (div_pos hW mt)]
    field_simp [hW.ne',mt.ne']
  exact ⟨K,hk,hk0,hm,hsym,restart_of_extraction k (degree_pos hq) source prior aux K T
    hW hT zp hs hp ha hk0 mp ma rfl Aeq cardT bin rounded raw⟩

open PhysicalChart RichPhysical
variable {n : ℕ} [NeZero n]

/-- Fixed-slack rich decision from uniform tests on the real cross-lens
intersection. The source and old auxiliary on rejection remain unchanged
apart from the measured convolution on the source side. -/
theorem physical_step (parent seed : State n) (prior aux B : ZMod n → ℝ)
    (T N D : Finset (ZMod n)) (shift : ZMod n)
    {θ C P cap j t d γ ε q U : ℝ}
    (hT : T.Nonempty) (hN : N.Nonempty) (hq : 1 < q) (hU : 0 < U)
    (hp : ∀ z, 0 ≤ prior z) (ha : ∀ z, 0 ≤ aux z) (hr : ∀ z, 0 ≤ B z)
    (mp : mass prior=1) (ma : mass aux=1) (mr : mass B=1)
    (capB : ∀ z, B z ≤ U) (cover : ∀ z u, 0<B z → u∈D → z+u∈N)
    (embed : ∀ y ∈ seed.A, y+shift∈parent.A)
    (hθ : 0<θ) (hC : 0≤C) (hγ : 0<γ) (cap0 : 0≤cap)
    (retained : θ*parent.density ≤ seed.density)
    (j1 : 1≤j) (d0 : 0<d) (large : 4*(Real.log 32+|Real.log θ|+γ)≤d*j)
    (bin : ∀ z∈T, Real.exp j ≤ (seed.frame.window.card:ℝ)*
      conv (conv (normalize (mask seed.A)) prior) aux z)
    (defbin : Real.log ((seed.frame.window.card:ℝ)/T.card) ≤ (t+1)*j)
    (rich : Real.log ((seed.frame.window.card:ℝ)/T.card)-j+d*j ≤
      MixedMoment.energy (seed.frame.window.card:ℝ) q (conv (normalize (mask T)) B))
    (budget : P ≤ (2+parent.profile.deficit)^(2+ε/20))
    (sampler : Trial T N D (mark T B (degree q) (seed.frame.window.card:ℝ)) B
      (degree q) (partition (degree q) T B) U (pricedFrame parent C P cap ε)) :
    ∃ V : Frame n, GainOn parent V (2*C) γ ε ∨
      ((∀ y, (seed.frame.window.card:ℝ)*conv (conv (normalize (mask seed.A)) prior)
          (normalize (mask V.window)) y ≤ Real.exp (cap*(2+parent.profile.deficit)^(-(ε/20)))) ∧
        d*j/2 ≤ MixedMoment.energy (seed.frame.window.card:ℝ) (nextOrder t d (degree q))
          (conv (conv (conv (normalize (mask seed.A)) prior) (normalize (mask V.window))) aux)) := by
  have w0 : 0 < (seed.frame.window.card:ℝ) := by exact_mod_cast seed.frame.window_nonempty.card_pos
  obtain ⟨K,⟨V,u,v,eq,fee,rank,rad,loss⟩,_,_,_,restart⟩ :=
    rich_from_uniform (normalize (mask seed.A)) prior aux B T N D hq w0 hT hN hU
      (norm_nonneg (mask_nonneg seed.A)) hp ha hr mp ma mr capB cover bin rich
      (pricedFrame parent C P cap ε) sampler
  subst K
  have width : V.logWidth ≤ parent.frame.logWidth+
      C*Real.log (2+parent.profile.rank*(2+parent.profile.deficit))^2 := by
    linarith [width_from_ratios parent.frame V rank rad]
  have p32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have aθ := abs_nonneg (Real.log θ)
  have nθ := neg_le_abs (Real.log θ)
  exact ⟨V,measured_or_restart parent seed V prior aux shift embed hp mp hθ hC hγ cap0 retained
    (by linarith) (by linarith) j1 d0 (by linarith) defbin budget fee width restart⟩

end R3.UniformRichLens
