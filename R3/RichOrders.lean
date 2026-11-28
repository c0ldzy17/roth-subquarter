import R3.RichRestart
import Mathlib.Analysis.MeanInequalitiesPow

/-! Real-order passage to the integer power used in the rich sift, followed
by an explicit order for a restart of fixed relative strength. -/
open Finset
open scoped BigOperators
namespace R3.RichOrders
open RichExtraction RichRestart

variable {X : Type*} [Fintype X]

private theorem atom_pos (f : X → ℝ) (h : ∑ x, f x = 1) : ∃ x, 0 < f x := by
  by_contra! bad
  have H := Finset.sum_nonpos (s := (Finset.univ : Finset X)) (f := f) (fun x _ => bad x)
  linarith

private theorem moment_pos (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∑ x, f x = 1) (p : ℝ) : 0 < ∑ x, (f x)^p := by
  obtain ⟨x,hx⟩ := atom_pos f h
  exact sum_pos' (fun z _ => Real.rpow_nonneg (hf z) p)
    ⟨x, mem_univ x, Real.rpow_pos_of_pos hx _⟩

private theorem cancel_atom {x a : ℝ} (hx : 0 ≤ x) (ha : 1 < a) :
    x*x^(a-1) = x^a := by
  by_cases hz : x = 0
  · simp [hz,Real.zero_rpow (by linarith : a ≠ 0)]
  · calc
      _ = x^(a-1)*x^((1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = x^((a-1)+1) := (Real.rpow_add (lt_of_le_of_ne hx (Ne.symm hz)) _ _).symm
      _ = _ := by ring_nf

/-- Normalized Rényi energy increases with its order on finite probability
laws. Zeros in the probability need no full-support assumption. -/
theorem energy_mono (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hm : ∑ x, f x = 1)
    {W p q : ℝ} (hW : 0 < W) (hp : 1 < p) (hpq : p ≤ q) :
    MixedMoment.energy W p f ≤ MixedMoment.energy W q f := by
  have hq : 1 < q := hp.trans_le hpq
  let a := (q-1)/(p-1)
  have ha : 1 ≤ a := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  have ratio : (p-1)*a = q-1 := by dsimp [a]; field_simp [(sub_pos.mpr hp).ne']
  have lower := Real.rpow_arith_mean_le_arith_mean_rpow univ f (fun x => (f x)^(p-1))
    (fun x _ => hf x) hm (fun x _ => Real.rpow_nonneg (hf x) _) ha
  simp_rw [← Real.rpow_mul (hf _), ratio, cancel_atom (hf _) hq,
    cancel_atom (hf _) hp] at lower
  have posP := moment_pos f hf hm p
  have posQ := moment_pos f hf hm q
  have logs := Real.log_le_log (Real.rpow_pos_of_pos posP a) lower
  rw [Real.log_rpow posP] at logs
  have weighted := mul_le_mul_of_nonneg_left logs (sub_pos.mpr hp).le
  rw [←mul_assoc,ratio] at weighted
  have quotient : Real.log (∑ x, (f x)^p)/(p-1) ≤
      Real.log (∑ x, (f x)^q)/(q-1) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hq)).mpr
    linarith
  have en {s : ℝ} (hs : 1 < s) : MixedMoment.energy W s f =
      Real.log (∑ x, (f x)^s)/(s-1) + Real.log W := by
    unfold MixedMoment.energy
    rw [Real.log_mul (moment_pos f hf hm s).ne' (Real.rpow_pos_of_pos hW _).ne',
      Real.log_rpow hW]
    field_simp [(sub_pos.mpr hs).ne']
  rw [en hp, en hq]
  exact add_le_add_left quotient _

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Restart order depending only on t, the sift degree k and the relative
height d. It is independent of the input size and of the selected height j. -/
noncomputable def nextOrder (t d : ℝ) (k : ℕ) : ℕ :=
  max 2 ⌈4*(t+1+((k:ℝ)+1)+Real.log 512)/d⌉₊

theorem next_strength (source prior aux K : G → ℝ) {W j b t d : ℝ} {k : ℕ}
    (rst : Restart source prior aux K W j (d*j) b k)
    (j1 : 1 ≤ j) (d0 : 0 < d) (bin : b ≤ (t+1)*j)
    (cost : 4*Real.log 32 ≤ d*j) :
    d*j/2 ≤ MixedMoment.energy W (nextOrder t d k) (conv (conv (conv source prior) K) aux) := by
  let s : ℝ := nextOrder t d k
  have s2 : 2 ≤ s := by
    change ((2:ℕ):ℝ) ≤ (nextOrder t d k : ℝ)
    exact Nat.cast_le.mpr (le_max_left 2 _)
  have sg : 4*(t+1+((k:ℝ)+1)+Real.log 512) ≤ s*d := by
    apply (div_le_iff₀ d0).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have les : d*j/2 ≤
      (s*(d*j-Real.log 32)-(b+((k:ℝ)+1)*(j-d*j)+Real.log 512))/(s-1) := by
    apply (le_div_iff₀ (by linarith : 0 < s-1)).mpr
    have sg' := mul_le_mul_of_nonneg_right sg (show 0 ≤ j by linarith)
    have sc := mul_le_mul_of_nonneg_left cost (show 0 ≤ s by linarith)
    have l512 : 0 ≤ Real.log 512 := Real.log_nonneg (by norm_num)
    have e512 : Real.log 512 ≤ Real.log 512*j := by nlinarith
    have gd : 0 ≤ d*j := mul_nonneg d0.le (by linarith)
    have kr : 0 ≤ ((k:ℝ)+1)*(d*j) := mul_nonneg (by positivity) gd
    nlinarith only [sg',sc,bin,e512,gd,kr]
  exact les.trans (rst.strength s (by linarith))

/-- The degree counts the extra representations, so the integer order of the
sift is degree(q)+1. -/
noncomputable def degree (q : ℝ) : ℕ := ⌈q-1⌉₊

theorem degree_pos {q : ℝ} (hq : 1 < q) : 1 ≤ degree q :=
  Nat.ceil_pos.mpr (sub_pos.mpr hq)

theorem degree_covers (q : ℝ) : q ≤ (degree q : ℝ)+1 := by
  have h : q-1 ≤ (degree q : ℝ) := Nat.le_ceil _
  linarith

noncomputable def partition (k : ℕ) (T : Finset G) (B : G → ℝ) : ℝ :=
  ∑ z, (conv (mask T) B z)^(k+1)

noncomputable def level (k : ℕ) (T : Finset G) (B : G → ℝ) (W : ℝ) : ℝ :=
  (T.card:ℝ) * Real.exp (MixedMoment.energy W ((k:ℝ)+1)
    (conv (normalize (mask T)) B))/(2*W)

theorem partition_pos (k : ℕ) (T : Finset G) (B : G → ℝ)
    (hT : T.Nonempty) (hB : ∀ z, 0 ≤ B z) (mB : mass B = 1) :
    0 < partition k T B := by
  have pos : 0 < mass (conv (mask T) B) := by
    rw [mass_conv,mass_mask,mB,mul_one]
    exact_mod_cast hT.card_pos
  obtain ⟨x,hx⟩ : ∃ x, 0 < conv (mask T) B x := by
    by_contra! bad
    exact (not_le.mpr pos) (Finset.sum_nonpos (fun x _ => bad x))
  apply sum_pos' (fun z _ => pow_nonneg (conv_nonneg (mask_nonneg T) hB z) _)
  exact ⟨x,mem_univ x,pow_pos hx _⟩

theorem integer_energy (k : ℕ) (T : Finset G) (B : G → ℝ) {W : ℝ} (hW : 0 < W) :
    MixedMoment.energy W ((k:ℝ)+1) (conv (normalize (mask T)) B) =
      Real.log (partition k T B*W^k/(T.card:ℝ)^(k+1))/(k:ℝ) := by
  let f := conv (normalize (mask T)) B
  have alt : (∑ z, (W*f z)^(k+1))/W = (∑ z, (f z)^((k:ℝ)+1))*W^k := by
    have cast : (k:ℝ)+1 = ((k+1:ℕ):ℝ) := by push_cast; rfl
    simp_rw [cast,Real.rpow_natCast,mul_pow]
    rw [←Finset.mul_sum,pow_succ W]
    field_simp [hW.ne']
  unfold MixedMoment.energy
  rw [show (k:ℝ)+1-1=(k:ℝ) by ring,Real.rpow_natCast]
  change Real.log ((∑ z,(f z)^((k:ℝ)+1))*W^k)/(k:ℝ) = _
  rw [← alt]
  exact congrArg (fun x : ℝ => Real.log x/(k:ℝ)) (moment_normalization k T B hW)

/-- The rich hypothesis can be tested at the actual real conjugate order q.
Rounding and the normalization of the partition, threshold and bin cardinality
are derived, with no bounds for these quantities required as extra inputs. -/
theorem restart_of_real_bin (source prior aux B : G → ℝ) (T N : Finset G)
    {W q j g U : ℝ} (hq : 1 < q) (hW : 0 < W) (hT : T.Nonempty) (hN : N.Nonempty)
    (hU : 0 < U) (hs : ∀ z, 0 ≤ source z) (hp : ∀ z, 0 ≤ prior z)
    (ha : ∀ z, 0 ≤ aux z) (hB : ∀ z, 0 ≤ B z)
    (mp : mass prior = 1) (ma : mass aux = 1) (mB : mass B = 1)
    (bin : ∀ z ∈ T, Real.exp j ≤ W*conv (conv source prior) aux z)
    (rich : Real.log (W/(T.card:ℝ))-j+g ≤
      MixedMoment.energy W q (conv (normalize (mask T)) B))
    (window : (G → ℝ) → Prop)
    (sampler : LensSampler (degree q) T N B (partition (degree q) T B) U
      (level (degree q) T B W) window) :
    ∃ K : G → ℝ, window K ∧ (∀ z, 0 ≤ K z) ∧ mass K = 1 ∧ reflect K = K ∧
      Restart source prior aux K W j g (Real.log (W/(T.card:ℝ))) (degree q) := by
  let k := degree q
  have hmT : 0 < mass (mask T) := by
    rw [mass_mask]
    exact_mod_cast hT.card_pos
  have mt : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have mNorm : ∑ z, conv (normalize (mask T)) B z = 1 := by
    change mass (conv (normalize (mask T)) B) = 1
    rw [mass_conv,normalize_mass hmT,mB,one_mul]
  apply restart_of_lens_sampler k (degree_pos hq) source prior aux B T N
    hW hT hN (partition_pos k T B hT hB mB) hU hs hp ha hB mp ma mB rfl rfl
    (integer_energy k T B hW) _ bin _ window sampler
  · rw [Real.exp_neg, Real.exp_log (div_pos hW mt)]
    field_simp [mt.ne',hW.ne']
  · exact rich.trans (energy_mono _ (conv_nonneg (norm_nonneg (mask_nonneg T)) hB)
      mNorm hW hq (degree_covers q))

end R3.RichOrders
