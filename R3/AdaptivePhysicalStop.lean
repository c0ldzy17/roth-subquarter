import R3.RealAdaptiveWalk

/-! Stop the physical adaptive posterior walk within finite additive support budgets. -/
open Finset
open scoped Pointwise BigOperators
namespace R3.RealShiftLaw
open AdaptiveEntropy AdditivePath
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem support_nonempty (p : Law G) {T : Finset G} (h : Supported p T) : T.Nonempty := by
  have hn : (∑ x, p.val x) ≠ 0 := by rw [p.total]; norm_num
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨x, h x hx⟩

theorem entropy_le_support (p : Law G) {T : Finset G} (h : Supported p T) :
    entropy p.val ≤ Real.log (T.card:ℝ) := by
  classical
  have ht := support_nonempty p h
  let u := uniform T ht
  have pos : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  have hu (x : G) (hx : p.val x ≠ 0) : u.val x = (T.card:ℝ)⁻¹ := by
    simp [u, uniform, Bohr.uniform, h x hx]
  have hc := entropy_cross p.val u.val p.nonneg u.nonneg p.total u.total
    (fun x hx => by rw [hu x hx.ne']; positivity)
  have he (x : G) : p.val x * Real.log (u.val x) = p.val x * (-Real.log T.card) := by
    by_cases hx : p.val x = 0
    · simp [hx]
    · rw [hu x hx, Real.log_inv]
  simpa only [he, ←sum_mul, p.total, one_mul, neg_neg] using hc

theorem entropy_uniform (T : Finset G) (ht : T.Nonempty) :
    entropy (uniform T ht).val = Real.log (T.card:ℝ) := by
  classical
  let p := uniform T ht
  change -(∑ x, p.val x * Real.log (p.val x)) = _
  have he (x : G) : p.val x * Real.log (p.val x) = p.val x * (-Real.log T.card) := by
    by_cases hx : x ∈ T
    · simp [p,uniform,Bohr.uniform,hx]
    · simp [p,uniform,Bohr.uniform,hx]
  simp_rw [he, ←sum_mul, p.total, one_mul, neg_neg]

noncomputable def update (a : Law G) (s : Law G × Law G) (m : ℕ) : Law G × Law G :=
  let k := displacement a s.1 m
  (s.1.smooth k, s.2.smooth k)

theorem reach_increases (S T : Finset G) (hs : S.Nonempty) (j : ℕ) :
    reach S T j ⊆ reach S T (j+1) := by
  obtain ⟨x,hx⟩ := hs
  have hz : (0:G) ∈ S-S := by simpa using sub_mem_sub hx hx
  intro y hy
  simpa [reach] using add_mem_add hy hz

theorem reach_monotone (S T : Finset G) (hs : S.Nonempty) :
    Monotone (reach S T) := monotone_nat_of_le_succ (reach_increases S T hs)

theorem path_supported (a : Law G) {S V W : Finset G} (ha : Supported a S)
    (x : ℕ → Law G × Law G) (hv : Supported (x 0).1 V) (hw : Supported (x 0).2 W)
    {N : ℕ} (legal : ∀ i<N, x (i+1)=x i ∨ ∃ m, x (i+1)=update a (x i) m) :
    ∀ j≤N, Supported (x j).1 (reach S V j) ∧ Supported (x j).2 (reach S W j) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨hv,hw⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1,h2⟩ := ih (by omega)
    rcases legal j (by omega) with hx|⟨m,hx⟩
    · rw [hx]
      exact ⟨fun y hy => reach_increases S V (support_nonempty a ha) j (h1 y hy),
        fun y hy => reach_increases S W (support_nonempty a ha) j (h2 y hy)⟩
    · rw [hx]
      exact ⟨smooth_supported _ _ _ _ h1 (displacement_supported a _ m S ha),
        smooth_supported _ _ _ _ h2 (displacement_supported a _ m S ha)⟩

theorem path_entropy_monotone (a : Law G) (x : ℕ → Law G × Law G)
    {n : ℕ} (legal : ∀ i<n, ∃ m, x (i+1)=update a (x i) m) :
    ∀ j≤n, entropy (x 0).1.val ≤ entropy (x j).1.val ∧
      entropy (x 0).2.val ≤ entropy (x j).2.val := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨m,hm⟩ := legal j (by omega)
    rw [hm]
    exact ⟨h1.trans (entropy_smooth _ _),h2.trans (entropy_smooth _ _)⟩

private theorem telescope (f : ℕ → ℝ) (n) :
    (∑ i ∈ range n, (f (i+1)-f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem smooth_origin (p : Law G) :
    (p.smooth (uniform {0} (singleton_nonempty 0))).val = p.val := by
  funext x
  change (∑ t, Bohr.uniform {0} t * p.val (x-t)) = _
  classical
  simp [Bohr.uniform]

theorem history_factor (a : Law G) (x : ℕ → Law G × Law G)
    {n : ℕ} (legal : ∀ i<n, ∃ m, x (i+1)=update a (x i) m) :
    ∀ j≤n, ∃ K : Law G, (x j).1.val = ((x 0).1.smooth K).val ∧
      (x j).2.val = ((x 0).2.smooth K).val := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨_,(smooth_origin _).symm,(smooth_origin _).symm⟩
  | succ j ih =>
    intro hj
    obtain ⟨K,hp,hq⟩ := ih (by omega)
    obtain ⟨m,hm⟩ := legal j (by omega)
    let k := displacement a (x j).1 m
    refine ⟨K.smooth k,?_,?_⟩
    · rw [hm]
      change RichExtraction.conv k.val (x j).1.val = _
      rw [hp]
      simp only [smooth_val,RichExtraction.conv_assoc]
    · rw [hm]
      change RichExtraction.conv k.val (x j).2.val = _
      rw [hq]
      simp only [smooth_val,RichExtraction.conv_assoc]

/-- The stopped laws are produced by the actual, current-source-dependent kernels. The
entropy budgets are computed from the two additive enlargements of the starting sets. -/
theorem select_from_laws (a : Law G) {S V W : Finset G} (ha : Supported a S)
    (p₀ q₀ : Law G) (sv : Supported p₀ V) (sw : Supported q₀ W) (v : G → ℝ) (hv : ∀ y, v y ∈ Set.Icc 0 1)
    (D : Finset ℕ) {M N : ℕ} (hM : 0<M) (hD : ∀ m∈D, 0<m ∧ m≤M)
    {A Q P : ℝ} (hA : 0<A) (hlen : Q < (N:ℝ)*(A/M))
    (hQ : Real.log ((reach S V N).card:ℝ)-entropy p₀.val ≤ Q)
    (hP : Real.log ((reach S W N).card:ℝ)-entropy q₀.val ≤ P) :
    ∃ (p q : Law G) (n : ℕ), n<N ∧
      Supported p (reach S V n) ∧ Supported q (reach S W n) ∧
      entropy p₀.val ≤ entropy p.val ∧ entropy q₀.val ≤ entropy q.val ∧
      (∀ m∈D, entropy (p.smooth (displacement a p m)).val-entropy p.val ≤ A/m) ∧
      |hit p q v-hit p₀ q₀ v| ≤
        2*Real.sqrt P * Real.sqrt (Q/A) ∧
      ∃ K : Law G, p.val = (p₀.smooth K).val ∧ q.val = (q₀.smooth K).val := by
  let st := (p₀,q₀)
  have hp (x : ℕ→Law G × Law G) (hx : x 0=st)
      (legal : ∀ i<N, x (i+1)=x i ∨ ∃ m∈D, x (i+1)=update a (x i) m) :
      ∀ j≤N, Supported (x j).1 (reach S V j) ∧ Supported (x j).2 (reach S W j) :=
    path_supported a ha x (by rw [hx]; exact sv) (by rw [hx]; exact sw)
      (fun i hi => (legal i hi).imp id (fun ⟨m,_,hm⟩ => ⟨m,hm⟩))
  have cap (T : Finset G) (p : Law G) {j : ℕ} (hj : j≤N) (hs : Supported p (reach S T j)) :
      entropy p.val ≤ Real.log ((reach S T N).card:ℝ) :=
    entropy_le_support p (fun y hy => reach_monotone S T (support_nonempty a ha) hj (hs y hy))
  obtain ⟨x,size,n,hx,hn,run,stop,recip⟩ := stopping_trajectory st D (update a)
    (fun s => entropy s.1.val) hA hM hD hlen (fun x hx legal j hj => by
      have h := cap V (x j).1 hj (hp x hx legal j hj).1
      change entropy (x j).1.val - entropy p₀.val ≤ Q
      linarith)
  have lg (i : ℕ) (hi : i<n) : ∃ m, x (i+1) = update a (x i) m :=
    ⟨size i,(run i hi).2.1⟩
  have su := path_supported a (V:=V) (W:=W) ha x (by rw [hx]; exact sv) (by rw [hx]; exact sw)
    (fun i hi => Or.inr (lg i hi)) n le_rfl
  obtain ⟨h1,h2⟩ := path_entropy_monotone a x lg n le_rfl
  rw [hx] at h1 h2
  refine ⟨(x n).1,(x n).2,n,hn,su.1,su.2,h1,h2,stop,?_,?_⟩
  rotate_left
  · have hf := history_factor a x lg n le_rfl
    simpa only [hx,st] using hf
  let f i := hit (x i).1 (x i).2 v
  let H i := entropy (x i).2.val
  let diff i := if i<n then H (i+1)-H i else 0
  have hdiff (i : ℕ) : 0≤diff i := by
    by_cases hi : i<n
    · simp only [diff,if_pos hi, H, (run i hi).2.1]
      exact sub_nonneg.mpr (entropy_smooth _ _)
    · simp [diff,hi]
  have hd (i : ℕ) (hi : i∈range n) : diff i=H (i+1)-H i := if_pos (mem_range.mp hi)
  have htotal : ∑ i∈range n, diff i ≤ P := by
    rw [sum_congr rfl hd,telescope]
    change entropy (x n).2.val - entropy (x 0).2.val ≤ _
    rw [hx]
    change entropy (x n).2.val - entropy q₀.val ≤ _
    linarith [cap W (x n).2 hn.le su.2]
  have e := adaptive_error (range n) diff (fun i => (1:ℝ)/size i)
    (fun i => |f (i+1)-f i|) (by norm_num : (0:ℝ)≤2) hdiff (fun _ => by positivity)
    (fun i hi => by
      rw [hd i hi]
      dsimp only [f,H]
      rw [(run i (mem_range.mp hi)).2.1]
      exact double_update a _ _ v hv (hD _ (run i (mem_range.mp hi)).1).1)
    htotal recip
  have ee := abs_sum_le_sum_abs (fun i => f (i+1)-f i) (range n)
  rw [telescope] at ee
  have out := ee.trans e
  change |hit (x n).1 (x n).2 v - hit (x 0).1 (x 0).2 v| ≤ _ at out
  simpa only [hx,st] using out

/-- The stopped laws are produced by the actual, current-source-dependent kernels. The
entropy budgets are computed from the two additive enlargements of the starting sets. -/
theorem select_stopped (a : Law G) {S V W : Finset G} (ha : Supported a S)
    (hV : V.Nonempty) (hW : W.Nonempty) (v : G → ℝ) (hv : ∀ y, v y ∈ Set.Icc 0 1)
    (D : Finset ℕ) {M N : ℕ} (hM : 0<M) (hD : ∀ m∈D, 0<m ∧ m≤M)
    {A Q P : ℝ} (hA : 0<A) (hlen : Q < (N:ℝ)*(A/M))
    (hQ : Real.log ((reach S V N).card:ℝ)-Real.log V.card ≤ Q)
    (hP : Real.log ((reach S W N).card:ℝ)-Real.log W.card ≤ P) :
    ∃ (p q : Law G) (n : ℕ), n<N ∧
      Supported p (reach S V n) ∧ Supported q (reach S W n) ∧
      Real.log V.card ≤ entropy p.val ∧ Real.log W.card ≤ entropy q.val ∧
      (∀ m∈D, entropy (p.smooth (displacement a p m)).val-entropy p.val ≤ A/m) ∧
      |hit p q v-hit (uniform V hV) (uniform W hW) v| ≤
        2*Real.sqrt P * Real.sqrt (Q/A) := by
  obtain ⟨p,q,n,hn,hp,hq,h1,h2,st,loss,_⟩ := select_from_laws a ha
    (uniform V hV) (uniform W hW) (uniform_supported V hV) (uniform_supported W hW)
    v hv D hM hD hA hlen (by simpa only [entropy_uniform] using hQ)
    (by simpa only [entropy_uniform] using hP)
  exact ⟨p,q,n,hn,hp,hq,(entropy_uniform V hV) ▸ h1,(entropy_uniform W hW) ▸ h2,st,loss⟩

end R3.RealShiftLaw
