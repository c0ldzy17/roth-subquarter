import R3.WeightedSpectrum

/-! A complete finite adaptive sampling bound with an actual posterior displacement.
Both the information fee and the hit loss refer to the very same realized law. -/
open Finset
open scoped Pointwise BigOperators
namespace R3.RealShiftLaw
open AdaptiveEntropy AdditivePath
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem iter_supported (k q : Law G) {S T : Finset G} (hk : Supported k (S-S))
    {n : ℕ} (hq : Supported q (reach S T n)) (j : ℕ) :
    Supported (iterateLaw q k j) (reach S T (n+j)) := by
  induction j with
  | zero => simpa [iterateLaw] using hq
  | succ j ih => exact smooth_supported _ _ _ _ ih hk

/-- The number of Fourier smoothing steps is 2^b. The sampling horizon is that
many times the base batch u, while the information price grows only linearly in b. -/
theorem priced_posterior (a p₀ q₀ : Law G) {S V W : Finset G}
    (ha : Supported a S) (sv : Supported p₀ V) (sw : Supported q₀ W)
    (v : G→ℝ) (hv : ∀ y, v y∈Set.Icc 0 1) (b u : ℕ) (hu : 0<u)
    {Q P : ℝ} (hQpos : 0<Q) (hPpos : 0≤P)
    (hQ : Real.log ((reach S V (2*2^b+1)).card:ℝ)-entropy p₀.val ≤ Q)
    (hP : Real.log ((reach S W (3*2^b)).card:ℝ)-entropy q₀.val ≤ P) :
    ∃ (p q K : Law G),
      p.val=(p₀.smooth K).val ∧ q.val=(q₀.smooth K).val ∧
      relativeInfo a p (2^b*u) ≤ ((b:ℝ)+1)*u*Q ∧
      |hit p (iterateLaw q (displacement a p (2^b*u)) (2^b)) v-hit p₀ q₀ v| ≤
        3*Real.sqrt (P/u) := by
  let t := 2^b
  let M := t*u
  let D := (range (b+1)).image (fun i => 2^i*u)
  have ht : 0<t := pow_pos (by decide) _
  have hM : 0<M := Nat.mul_pos ht hu
  have hu' : (0:ℝ)<u := by exact_mod_cast hu
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hA : 0<(u:ℝ)*Q := mul_pos hu' hQpos
  have len : Q < ((2*t:ℕ):ℝ)*((u:ℝ)*Q/M) := by
    dsimp only [M]
    push_cast
    field_simp
    nlinarith [mul_pos (mul_pos ht' hu') hQpos]
  have bounds (m : ℕ) (hm : m∈D) : 0<m ∧ m≤M := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact ⟨Nat.mul_pos (pow_pos (by decide) _) hu,
      Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by simpa using hi))⟩
  have hSne := support_nonempty a ha
  have logmono (T : Finset G) {i j : ℕ} (hij : i≤j) (he : (reach S T i).Nonempty) :
      Real.log ((reach S T i).card:ℝ) ≤ Real.log ((reach S T j).card:ℝ) :=
    Real.log_le_log (by exact_mod_cast card_pos.mpr he)
      (by exact_mod_cast card_le_card (reach_monotone S T hSne hij))
  have vne (i : ℕ) : (reach S V i).Nonempty := (support_nonempty p₀ sv).mono
    (reach_monotone S V hSne (Nat.zero_le i))
  have wne (i : ℕ) : (reach S W i).Nonempty := (support_nonempty q₀ sw).mono
    (reach_monotone S W hSne (Nat.zero_le i))
  obtain ⟨p,q,n,hn,sp,sq,ep,eq,st,he,K,hp,hq⟩ :=
    select_from_laws (P:=P) a ha p₀ q₀ sv sw v hv D hM bounds hA len
      (by linarith [logmono V (show 2*t≤2*t+1 by omega) (vne (2*t))])
      (by linarith [logmono W (show 2*t≤3*t by omega) (wne (2*t))])
  have cap {T : Finset G} {i j : ℕ} (p' : Law G)
      (hs : Supported p' (reach S T i)) (hij : i≤j) :
      entropy p'.val ≤ Real.log ((reach S T j).card:ℝ) :=
    entropy_le_support _ (fun x hx => reach_monotone S T hSne hij (hs x hx))
  have first := information_increment a p 0 u
  rw [empty_information,zero_add,sub_zero] at first
  have hbase : relativeInfo a p u ≤ (u:ℝ)*Q := by
    apply first.trans
    apply mul_le_mul_of_nonneg_left _ hu'.le
    have hs := smooth_supported p (displacement a p 0) _ _ sp (displacement_supported a p 0 S ha)
    have e := cap (p.smooth (displacement a p 0)) (i:=n+1) hs (j:=2*t+1) (by omega)
    change Real.log ((reach S V (2*t+1)).card:ℝ) - entropy p₀.val ≤ Q at hQ
    linarith
  have hh := fixed_dyadic_price a p u b hu hbase (A:=(u:ℝ)*Q) (fun j hj =>
    st (2^j*u) (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))
  refine ⟨p,q,K,hp,hq,by nlinarith only [hh],?_⟩
  let k := displacement a p M
  let r := iterateLaw q k t
  have dr := hit_path a p q v hv hM ht
  change (hit p r v-hit p q v)^2 ≤ ((t:ℝ)/M)*(entropy r.val-entropy q.val) at dr
  have er := cap r (iter_supported k q (displacement_supported a p M S ha) sq t)
    (j:=3*t) (by omega)
  change Real.log ((reach S W (3*t)).card:ℝ)-entropy q₀.val ≤ P at hP
  have md : (t:ℝ)/M=1/(u:ℝ) := by dsimp [M]; push_cast; field_simp
  rw [md] at dr
  have d1 : |hit p r v-hit p q v| ≤ Real.sqrt (P/u) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (div_nonneg hPpos hu'.le)]
    refine dr.trans ?_
    calc
      _ ≤ (1/(u:ℝ))*P := mul_le_mul_of_nonneg_left (by linarith only [er,hP,eq]) (by positivity)
      _ = _ := by ring
  have hrel : Q/((u:ℝ)*Q)=1/(u:ℝ) := by field_simp
  rw [hrel] at he
  have hs : Real.sqrt P * Real.sqrt (1/(u:ℝ))=Real.sqrt (P/u) := by
    rw [←Real.sqrt_mul hPpos]; congr 1; ring
  have tot := abs_sub_le (hit p r v) (hit p q v) (hit p₀ q₀ v)
  change |hit p r v-hit p₀ q₀ v| ≤ _
  nlinarith only [tot,d1,he,hs]

end R3.RealShiftLaw
