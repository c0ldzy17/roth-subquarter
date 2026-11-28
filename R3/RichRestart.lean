import R3.RichExtraction
import R3.MixedMoment

/-! A rich bin gives both a new moment and a peak of the original source,
on the very kernel selected by terminal extraction. -/
open Finset
open scoped BigOperators
namespace R3.RichRestart
open RichExtraction
variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- An extracted set of size at least W exp(-v) and height at least exp(u)
gives the following restart at every real order s > 1. -/
theorem energy_of_level (R : Finset G) (f : G → ℝ) {W s u v : ℝ}
    (hW : 0 < W) (hs : 1 < s) (hf : ∀ z, 0 ≤ f z)
    (size : W * Real.exp (-v) ≤ R.card)
    (height : ∀ z ∈ R, Real.exp u ≤ W * f z) :
    (s * u - v) / (s-1) ≤ MixedMoment.energy W s f := by
  have hs0 : 0 ≤ s := by linarith
  have hpartial : (R.card : ℝ) * Real.exp (s*u) ≤ ∑ z, (W*f z)^s := by
    calc
      _ = ∑ _z ∈ R, (Real.exp u)^s := by
        rw [sum_const, nsmul_eq_mul, ← Real.exp_mul]
        congr 2
        ring
      _ ≤ ∑ z ∈ R, (W*f z)^s := sum_le_sum fun z hz =>
        Real.rpow_le_rpow (Real.exp_pos u).le (height z hz) hs0
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun z _ _ => Real.rpow_nonneg (mul_nonneg hW.le (hf z)) _)
  have scaled : (∑ z, (W*f z)^s)/W = (∑ z, (f z)^s)*W^(s-1) := by
    simp_rw [Real.mul_rpow hW.le (hf _)]
    rw [← Finset.mul_sum, Real.rpow_sub hW, Real.rpow_one]
    ring
  have low : Real.exp (s*u-v) ≤ (∑ z, (f z)^s)*W^(s-1) := by
    rw [← scaled, le_div_iff₀ hW]
    calc
      _ = W * Real.exp (-v) * Real.exp (s*u) := by
        rw [mul_assoc, ← Real.exp_add, show -v + s*u = s*u-v by ring, mul_comm]
      _ ≤ _ := (mul_le_mul_of_nonneg_right size (Real.exp_pos _).le).trans hpartial
  exact div_le_div_of_nonneg_right
    (by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) low)
    (by linarith)

/-- Exact expression for the unnormalised partition function at the selected
bin. The power is k+1, while the energy normalises by k. -/
theorem partition_exp {k : ℕ} (hk : 1 ≤ k) {m W Z M A b : ℝ}
    (hm : 0 < m) (hW : 0 < W) (hZ : 0 < Z)
    (hM : M = Z * W^k / m^(k+1)) (hA : A = Real.log M / (k:ℝ))
    (hb : m = W * Real.exp (-b)) :
    Z = W * Real.exp ((k:ℝ)*A - ((k:ℝ)+1)*b) := by
  have hMr : 0 < M := by rw [hM]; positivity
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hscale : (k:ℝ)*A = Real.log M := by rw [hA]; field_simp
  have hpow : Real.exp (-((k:ℝ)+1)*b) = (Real.exp (-b))^(k+1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [sub_eq_add_neg, Real.exp_add, hscale, Real.exp_log hMr,
    show -(((k:ℝ)+1)*b) = -((k:ℝ)+1)*b by ring, hpow, hM, hb, mul_pow]
  rw [pow_succ W k]
  field_simp [hW.ne', (Real.exp_pos (-b)).ne']

/-- Retain the actual rich energy in the cardinality estimate. This gives the
price b+(k+1)(j-g), instead of paying (k+2)b at every restart. -/
theorem rich_card {k : ℕ} {W m Z A b j g R : ℝ} (hW : 0 < W)
    (hm : m = W * Real.exp (-b))
    (hZ : Z = W * Real.exp ((k:ℝ)*A - ((k:ℝ)+1)*b))
    (rich : b-j+g ≤ A)
    (raw : Z*(m*Real.exp A/(2*W))/256 ≤ R) :
    W * Real.exp (-(b+((k:ℝ)+1)*(j-g)+Real.log 512)) ≤ R := by
  have identity :
      Z*(m*Real.exp A/(2*W))/256 =
        W * Real.exp (((k:ℝ)+1)*A-((k:ℝ)+2)*b-Real.log 512) := by
    rw [hZ, hm, Real.exp_sub (((k:ℝ)+1)*A-((k:ℝ)+2)*b) (Real.log 512), Real.exp_log (by norm_num : (0:ℝ)<512)]
    rw [show ((k:ℝ)+1)*A-((k:ℝ)+2)*b = ((k:ℝ)*A-((k:ℝ)+1)*b)+(-b)+A by ring]
    rw [Real.exp_add, Real.exp_add]
    field_simp [hW.ne']
    ring
  rw [identity] at raw
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hW.le).trans raw
  nlinarith [mul_le_mul_of_nonneg_left rich
    (show 0 ≤ (k:ℝ)+1 by positivity)]

/-- Source level transport through the actual smoothing kernel. -/
theorem bin_to_level (T : Finset G) (h K : G → ℝ) {W A b j g : ℝ}
    (hW : 0 < W) (hh : ∀ z, 0 ≤ h z) (hK : ∀ z, 0 ≤ K z)
    (cardT : (T.card : ℝ) = W * Real.exp (-b))
    (bin : ∀ z ∈ T, Real.exp j ≤ W * h z) (rich : b-j+g ≤ A)
    (z : G) (hz : ((T.card:ℝ)*Real.exp A/(2*W))/16 ≤ conv (mask T) K z) :
    Real.exp (g-Real.log 32) ≤ W * conv h K z := by
  classical
  have dominated (y : G) : Real.exp j * mask T y ≤ W*h y := by
    by_cases hy : y ∈ T
    · simpa [mask,hy] using bin y hy
    · simp [mask,hy,mul_nonneg hW.le (hh y)]
  have hconv : Real.exp j * conv (mask T) K z ≤ W * conv h K z := by
    unfold conv
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_le_sum fun y _ => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (dominated y) (hK (z-y))
  have eq : Real.exp j * (((T.card:ℝ)*Real.exp A/(2*W))/16) =
      Real.exp (j-b+A-Real.log 32) := by
    rw [cardT, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<32)]
    rw [sub_eq_add_neg j b, Real.exp_add, Real.exp_add]
    field_simp [hW.ne']
    ring
  calc
    _ ≤ Real.exp (j-b+A-Real.log 32) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [← eq]
      exact (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans hconv

/-- A high value after several convolutions certifies a peak of the original
source convolved with the same measured kernel. -/
theorem original_peak (source prior aux K : G → ℝ) {W H : ℝ}
    (hW : 0 ≤ W) (hp : ∀ z, 0 ≤ prior z) (ha : ∀ z, 0 ≤ aux z)
    (mp : mass prior = 1) (ma : mass aux = 1) (z : G)
    (hit : H ≤ W * conv (conv (conv source prior) aux) K z) :
    ∃ x, H ≤ W * conv source K x := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (conv source K)
    (show (Finset.univ : Finset G).Nonempty from Finset.univ_nonempty)
  have cap := cap_conv (conv source K) (conv prior aux) (conv source K x)
    (fun y => hx y (mem_univ _)) (conv_nonneg hp ha)
    (by rw [mass_conv, mp, ma, one_mul]) z
  have eq : conv (conv (conv source prior) aux) K =
      conv (conv source K) (conv prior aux) := by
    rw [conv_assoc source prior aux, conv_assoc, conv_comm (conv prior aux) K, conv_assoc]
  rw [eq] at hit
  exact ⟨x,hit.trans (mul_le_mul_of_nonneg_left cap hW)⟩

/-- Consequences attached to the actual kernel. The same old auxiliary is
retained while the source itself is updated from source*prior to
(source*prior)*K. -/
structure Restart (source prior aux K : G → ℝ) (W j g b : ℝ) (k : ℕ) : Prop where
  subset :
    ∃ R : Finset G, W*Real.exp (-(b+((k:ℝ)+1)*(j-g)+Real.log 512)) ≤ R.card ∧
      ∀ z ∈ R, Real.exp (g-Real.log 32) ≤ W*conv (conv (conv source prior) K) aux z
  strength : ∀ s : ℝ, 1 < s →
    (s*(g-Real.log 32) - (b+((k:ℝ)+1)*(j-g)+Real.log 512))/(s-1) ≤
      MixedMoment.energy W s (conv (conv (conv source prior) K) aux)
  peak : ∃ x, Real.exp (g-Real.log 32) ≤ W * conv source K x

/-- A raw cardinality output of RichExtraction.terminal_extraction restarts
the actual source and gives the peak used to price this same kernel. -/
theorem restart_of_extraction (k : ℕ) (hk : 1 ≤ k)
    (source prior aux K : G → ℝ) (T : Finset G)
    {W Z M A b j g : ℝ} (hW : 0 < W) (hT : T.Nonempty)
    (hZ : 0 < Z) (hs : ∀ z, 0 ≤ source z) (hp : ∀ z, 0 ≤ prior z)
    (ha : ∀ z, 0 ≤ aux z) (hK : ∀ z, 0 ≤ K z)
    (mp : mass prior = 1) (ma : mass aux = 1)
    (hM : M = Z * W^k / (T.card:ℝ)^(k+1)) (hA : A = Real.log M/(k:ℝ))
    (cardT : (T.card:ℝ) = W * Real.exp (-b))
    (bin : ∀ z ∈ T, Real.exp j ≤ W * conv (conv source prior) aux z)
    (rich : b-j+g ≤ A)
    (raw : Z*((T.card:ℝ)*Real.exp A/(2*W))/256 ≤
      ((Finset.univ.filter (fun z => ((T.card:ℝ)*Real.exp A/(2*W))/16 ≤
        conv (mask T) K z)).card : ℝ)) :
    Restart source prior aux K W j g b k := by
  classical
  let R := Finset.univ.filter (fun z => ((T.card:ℝ)*Real.exp A/(2*W))/16 ≤ conv (mask T) K z)
  have card_pos : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have sz : W*Real.exp (-(b+((k:ℝ)+1)*(j-g)+Real.log 512)) ≤ R.card :=
    rich_card hW cardT (partition_exp hk card_pos hW hZ hM hA cardT) rich raw
  have level (z : G) (hz : z ∈ R) :
      Real.exp (g-Real.log 32) ≤ W*conv (conv (conv source prior) aux) K z :=
    bin_to_level T _ K hW (conv_nonneg (conv_nonneg hs hp) ha) hK cardT bin rich z
      (Finset.mem_filter.mp hz).2
  have swap : conv (conv (conv source prior) aux) K = conv (conv (conv source prior) K) aux := by
    rw [conv_assoc, conv_comm aux K, ← conv_assoc]
  have level' (z : G) (hz : z ∈ R) := (show
      Real.exp (g-Real.log 32) ≤ W*conv (conv (conv source prior) K) aux z from
      by simpa only [←swap] using level z hz)
  have rpos : 0 < (R.card : ℝ) := lt_of_lt_of_le (mul_pos hW (Real.exp_pos _)) sz
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by exact_mod_cast rpos)
  exact ⟨⟨R,sz,level'⟩, fun s h => energy_of_level R _ hW h
    (conv_nonneg (conv_nonneg (conv_nonneg hs hp) hK) ha) sz level',
    original_peak source prior aux K hW.le hp ha mp ma z (level z hz)⟩

/-- The extraction sampler's contract.  The probability laws it receives are
the two explicit conditional lenses of the rich bin. -/
def LensSampler (k : ℕ) (T N : Finset G) (B : G → ℝ) (Z U t : ℝ)
    (window : (G → ℝ) → Prop) : Prop :=
  ∀ v : Fin k → G, 0 < lensWeight (mask T) B Z v →
    let F := Finset.univ.filter (fun z => t ≤ conv (mask T) B z)
    1/4 ≤ hit F (conv (normalize (leftLens (mask T) v)) (normalize (rightLens B v))) →
    1/mass (leftLens (mask T) v) ≤ 16*(1/Z) →
    mass (rightLens (mask N) v) * U^(k+1) / mass (rightLens B v) ≤
      16*((T.card : ℝ) * ((N.card : ℝ)^(k+1)*U^(k+1)) / Z) →
    ∃ K ω : G → ℝ, window K ∧ (∀ z, 0 ≤ K z) ∧ mass K = 1 ∧ reflect K = K ∧
      (∀ z, 0 ≤ ω z) ∧ mass ω = 1 ∧ 1/8 ≤ hit F
        (conv (conv (normalize (leftLens (mask T) v)) (conv (normalize (rightLens B v)) ω)) K)

/-- Under the *local* lens-sampler hypothesis, terminal extraction constructs
a single kernel for both alternatives of the rich branch. -/
theorem restart_of_lens_sampler (k : ℕ) (hk : 1 ≤ k)
    (source prior aux B : G → ℝ) (T N : Finset G)
    {W Z M A b j g U : ℝ} (hW : 0 < W) (hT : T.Nonempty) (hN : N.Nonempty)
    (hZ : 0 < Z) (hU : 0 < U) (hs : ∀ z, 0 ≤ source z) (hp : ∀ z, 0 ≤ prior z)
    (ha : ∀ z, 0 ≤ aux z) (hB : ∀ z, 0 ≤ B z)
    (mp : mass prior = 1) (ma : mass aux = 1) (mB : mass B = 1)
    (part : Z = ∑ z, (conv (mask T) B z)^(k+1))
    (hM : M = Z * W^k / (T.card:ℝ)^(k+1)) (hA : A = Real.log M/(k:ℝ))
    (cardT : (T.card:ℝ) = W * Real.exp (-b))
    (bin : ∀ z ∈ T, Real.exp j ≤ W * conv (conv source prior) aux z)
    (rich : b-j+g ≤ A) (window : (G → ℝ) → Prop)
    (sampler : LensSampler k T N B Z U ((T.card:ℝ)*Real.exp A/(2*W)) window) :
    ∃ K : G → ℝ, window K ∧ (∀ z, 0 ≤ K z) ∧ mass K = 1 ∧ reflect K = K ∧
      Restart source prior aux K W j g b k := by
  classical
  let t := (T.card:ℝ)*Real.exp A/(2*W)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htail : (T.card:ℝ)*t^k ≤ Z/2 := by
    simpa only [t, hA] using canonical_tail k hk
      (show 0 < (T.card:ℝ) by exact_mod_cast hT.card_pos) hW hZ hM
  let witness (K : G → ℝ) := window K ∧ (∀ z, 0 ≤ K z) ∧ mass K = 1 ∧ reflect K = K
  obtain ⟨K,⟨hw,hk0,hm,hsym⟩,raw⟩ := terminal_extraction k T N B hT hN hB mB Z U t
    hZ hU ht part htail witness (by
      intro v hv
      dsimp only
      intro hhit hc1 hc2
      obtain ⟨K,ω,hw,hk0,hm,hsym,ho0,hom,hit⟩ := sampler v hv hhit hc1 hc2
      exact ⟨K,ω,⟨hw,hk0,hm,hsym⟩,hk0,hm,hsym,ho0,hom,hit⟩)
  exact ⟨K,hw,hk0,hm,hsym,restart_of_extraction k hk source prior aux K T hW hT hZ hs hp ha
    hk0 mp ma hM hA cardT bin rich raw⟩

end R3.RichRestart
