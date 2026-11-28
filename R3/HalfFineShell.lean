import R3.FinePhysicalShell

/-! Fine and protected regularity with simultaneous integer shell tolerances
and a factor-two radius reserve, including integrally degenerate axes. -/

open Finset
namespace R3.FinePhysicalShell
open PhysicalChart (Frame State GainOn)
open RichExtraction (conv)

private theorem exists_tempered (v : ℕ → ℝ) (hv : Monotone v) (hv₀ : 0<v 0)
    {k : ℕ} {a : ℝ} (ha : 1≤a) (endpt : v (2*k) < a^k*v 0) :
    ∃ j<k, ∀ l≤k, v (j+l) ≤ a^l*v j := by
  classical
  have hap : 0<a := by linarith
  obtain ⟨j,hj,hm⟩ := (range (2*k+1)).exists_max_image
    (fun t => v t / a^t) ⟨0,by simp⟩
  have hjle : j ≤ 2*k := by simpa using hj
  have hzero := hm 0 (by simp)
  simp only [pow_zero, div_one] at hzero
  have start := (le_div_iff₀ (pow_pos hap j)).mp hzero
  have hlt : j<k := by
    by_contra! hh
    have hpower := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hh) hv₀.le
    have := hv hjle
    linarith
  refine ⟨j,hlt,fun l hl => ?_⟩
  have ht := hm (j+l) (mem_range.mpr (by omega))
  have quot := (div_le_div_iff₀ (pow_pos hap _) (pow_pos hap _)).mp ht
  rw [pow_add] at quot
  apply le_of_mul_le_mul_right (a := a^j) (by simpa only [mul_assoc, mul_comm, mul_left_comm] using quot) (pow_pos hap j)

private theorem small_power {t : ℝ} {m : ℕ} (ht : 0 ≤ t) (h1 : t ≤ 1)
    (hm : (m:ℝ)*t ≤ 1/2) : (1+t)^m ≤ 2 := by
  have low := one_add_mul_le_pow (a := -t) (by linarith) m
  have hl : 1/2 ≤ (1-t)^m := by
    rw [sub_eq_add_neg]
    linarith only [low,hm]
  have high : ((1+t)*(1-t))^m ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg t])
  rw [mul_pow] at high
  have use := mul_le_mul_of_nonneg_left hl (show 0 ≤ (1+t)^m by positivity)
  calc
    (1+t)^m = ((1+t)^m*(1/2))*2 := by rw [mul_assoc]; norm_num
    _ ≤ ((1+t)^m*(1-t)^m)*2 := mul_le_mul_of_nonneg_right use (by norm_num)
    _ ≤ 1*2 := mul_le_mul_of_nonneg_right high (by norm_num)
    _ = 2 := one_mul _

theorem exists_half_radius_fine {n : ℕ} [NeZero n] (B : Frame n) :
    ∃ V : Frame n, V.rank = B.rank ∧ V.window ⊆ B.window ∧
      V.radius = B.radius/2 ∧ Fine V := by
  let k := bandSteps B.rank
  let K := 4*k
  have hk : 0<k := by dsimp [k,bandSteps]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  let w (j : ℕ) (i : Fin B.rank) := B.width i/2 + (j*B.width i)/K
  let v (j : ℕ) : ℝ := (Bohr.window B.freq (w j)).card
  have wm {a b : ℕ} (hab : a≤b) (i : Fin B.rank) : w a i ≤ w b i :=
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hab)) _
  have vm : Monotone v := by
    intro a b hab
    dsimp only [v]
    exact_mod_cast Finset.card_le_card (Bohr.mono B.freq (wm hab))
  have wle {j : ℕ} (hj : j ≤ 2*k) (i : Fin B.rank) : w j i ≤ B.width i := by
    have mul := Nat.div_mul_le_self (j*B.width i) K
    have hh := Nat.mul_le_mul_right (B.width i) hj
    have cap : ((j*B.width i)/K)*2 ≤ B.width i := by
      apply Nat.le_of_mul_le_mul_right (c := 2*k)
      · calc
          _ = ((j*B.width i)/K)*K := by dsimp [K]; ring
          _ ≤ j*B.width i := mul
          _ ≤ _ := by simpa [Nat.mul_comm] using hh
      · omega
    dsimp only [w]
    omega
  have hp : 0<v 0 := by
    dsimp only [v]
    exact_mod_cast Finset.card_pos.mpr ⟨0, Bohr.zero_mem B.freq (w 0)⟩
  have pack : v (2*k) ≤ 5^B.rank*v 0 := by
    have h := Bohr.local_packing B.freq (w (2*k)) (w 0)
    have ht : (Bohr.window B.freq (w (2*k))).card ≤ 5^B.rank*(Bohr.window B.freq (w 0)).card := by
      apply h.trans
      apply Nat.mul_le_mul_right
      calc
        _ ≤ ∏ _i : Fin B.rank, (5:ℕ) := by
          apply Finset.prod_le_prod
          intro i _
          have hwidth := wle (j := 2*k) le_rfl i
          have den : w 0 i = B.width i/2 := by simp [w]
          rw [den]
          have dd : 2*w (2*k) i/(B.width i/2+1) ≤ 4 :=
            Nat.div_le_of_le_mul (by omega)
          omega
        _ = _ := by simp
    dsimp only [v]
    exact_mod_cast ht
  have hb : (5:ℝ)^B.rank < (1+1/100000:ℝ)^k := by
    simpa only [k,bandSteps] using Bohr.regular_budget (e := (1/100000:ℝ))
      (by norm_num) (m := 500000) (by norm_num) B.rank
  obtain ⟨j,hj,band⟩ := exists_tempered v vm hp (by norm_num : (1:ℝ)≤1+1/100000)
    (pack.trans_lt (mul_lt_mul_of_pos_right hb hp))
  let V : Frame n := {
    rank := B.rank
    freq := B.freq
    width := w j
    radius := B.radius/2
    radius_pos := div_pos B.radius_pos (by norm_num)
    radius_le := by linarith [B.radius_le]
    fits := by
      intro i
      have zero : 0 ≤ j*B.width i/K := Nat.zero_le _
      have hw : B.width i+1 ≤ 2*(w j i+1) := by dsimp only [w]; omega
      have hw' : (B.width i:ℝ)+1 ≤ 2*((w j i:ℝ)+1) := by exact_mod_cast hw
      linarith [B.fits i] }
  have plus (m D : ℕ) (hDK : K≤m*D) (i : Fin B.rank) :
      w j i+w j i/D ≤ w (j+m) i := by
    have help : w j i/D ≤ m*B.width i/K := by
      apply (Nat.le_div_iff_mul_le hK).2
      calc
        _ ≤ (w j i/D)*(m*D) := Nat.mul_le_mul_left _ hDK
        _ = m*((w j i/D)*D) := by ring
        _ ≤ m*(w j i) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ m*B.width i := Nat.mul_le_mul_left _ (wle (by omega) i)
    have add : (j*B.width i)/K + (m*B.width i)/K ≤ (j*B.width i+m*B.width i)/K := Nat.div_add_div_le_add_div
    dsimp only [w] at *
    rw [Nat.add_mul]
    omega
  refine ⟨V,rfl,Bohr.mono B.freq (wle (by omega)),rfl,?_,?_⟩
  · have bound := band 1 (by omega)
    rw [pow_one] at bound
    apply le_trans _ bound
    have incl := Bohr.mono B.freq (plus 1 (scaleDiv B.rank) (by dsimp [K,k,scaleDiv,bandSteps]; omega))
    change ((Bohr.window B.freq (fun i => w j i+w j i/scaleDiv B.rank)).card:ℝ) ≤ ((Bohr.window B.freq (w (j+1))).card:ℝ)
    exact_mod_cast Finset.card_le_card incl
  · have bound := band 2000 (by dsimp [k,bandSteps]; omega)
    have factor : (1+1/100000:ℝ)^2000 ≤ 2 := small_power (by norm_num) (by norm_num) (by norm_num)
    have price := bound.trans (mul_le_mul_of_nonneg_right factor (by dsimp [v]; positivity))
    have incl := Bohr.mono B.freq (plus 2000 (1024*(B.rank+2)) (by dsimp [K,k,bandSteps]; omega))
    dsimp only [v] at price
    change _ ≤ 2*(Bohr.window B.freq (w j)).card
    exact (Finset.card_le_card incl).trans (by exact_mod_cast price)

/-- The density witness is the same g, with unchanged rank cost. The one
extra log-radius charge required from the parent is exactly log 2. -/
theorem fine_gain_of_pointwise {n : ℕ} [NeZero n] (s : State n) (B : Frame n)
    (p : ZMod n → ℝ) (z : ZMod n) {C γ ε g : ℝ}
    (hp : ∀ x, 0≤p x) (hm : RichExtraction.mass p=1) (hg : 0<g)
    (hγ : γ ≤ Real.log g)
    (hit : ∀ b ∈ B.window, g ≤ (s.frame.window.card:ℝ)*conv (Bohr.uniform s.A) p (z-b))
    (rank : (B.rank:ℝ)-s.frame.rank ≤ C*(2+s.profile.deficit)^(2+3*(ε/20))*Real.log g)
    (width : B.logWidth+Real.log 2 ≤
        s.frame.logWidth+C*Real.log (2+s.profile.rank*(2+s.profile.deficit))^2) :
    ∃ V : Frame n, Fine V ∧ GainOn s V C γ ε := by
  obtain ⟨V, hRank, incl, hRadius, hv⟩ := exists_half_radius_fine B
  refine ⟨V, hv, p,z,g,hp,hm,hg,hγ, DensePhysical.average_subset _ _ V.window_nonempty incl z hit,
    by simpa [hRank] using rank, ?_⟩
  have widthEq : V.logWidth = B.logWidth+Real.log 2 := by
    unfold Frame.logWidth
    rw [hRank,hRadius,div_div_eq_mul_div]
    have eq : ((2+(B.rank:ℝ))*2)/B.radius = ((2+(B.rank:ℝ))/B.radius)*2 := by ring
    rw [eq, Real.log_mul (by have := B.radius_pos; positivity) (by norm_num)]
  exact widthEq.trans_le width

end R3.FinePhysicalShell
