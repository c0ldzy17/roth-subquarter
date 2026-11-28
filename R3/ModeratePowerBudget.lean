import R3.ModeratePhysicalPrice

/-! Explicit subquarter-compatible powers in the moderate transfer price.
The receiver budget, reciprocal error and frequency cutoff retain their
different powers. In particular the squared error is accounted for twice. -/
namespace R3.ModeratePhysicalPrice

theorem one_add_log_le {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) :
    1+Real.log L ≤ (1+1/δ)*L^δ := by
  have l : 0 ≤ L := by linarith
  have h := Real.log_le_rpow_div l hδ
  have p := Real.one_le_rpow hL hδ.le
  calc
    _ ≤ L^δ + L^δ/δ := add_le_add p h
    _ = _ := by ring

/-- Scale the actual fee using separate prices for the receiver, reciprocal
error and dyadic index. Integer-rounding constants are included. -/
theorem unitFee_power (b : ℕ) {L P e A B E p t d : ℝ}
    (hL : 1 ≤ L) (hP : 0 ≤ P) (he : 0 < e) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (_hE : 0 ≤ E) (hp : 0 ≤ p) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (receiver : P ≤ A*L^p) (cutoff : (b:ℝ)+1 ≤ B*L^d)
    (err : 1/e ≤ E*L^t) :
    unitFee b P e ≤ (16*B*(2+9*A*E^2)+(16*Real.log 4+1))*L^(p+2*t+d) := by
  have pos : 0 < L := by linarith
  have err2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1/e) err 2
  have pr := mul_le_mul receiver err2 (by positivity) (by positivity)
  have pre : P/e^2 ≤ A*E^2*L^(p+2*t) := by
    calc
      P/e^2 = P*(1/e)^2 := by ring
      _ ≤ (A*L^p)*(E*L^t)^2 := pr
      _ = A*E^2*(L^p*(L^t*L^t)) := by ring
      _ = _ := by rw [←Real.rpow_add pos, ←Real.rpow_add pos]; congr 2; ring
  have subpow : 1 ≤ L^(p+2*t) := Real.one_le_rpow hL (by linarith)
  have middle : 2+9*P/e^2 ≤ (2+9*A*E^2)*L^(p+2*t) := by
    calc
      _ = 2*1+9*(P/e^2) := by ring
      _ ≤ 2*(L^(p+2*t))+9*(A*E^2*L^(p+2*t)) := by gcongr
      _ = _ := by ring
  have product := mul_le_mul cutoff middle (show 0 ≤ 2+9*P/e^2 by positivity) (by positivity)
  have product' : ((b:ℝ)+1)*(2+9*P/e^2) ≤ B*(2+9*A*E^2)*L^(p+2*t+d) := by
    refine product.trans_eq ?_
    rw [Real.rpow_add pos (p+2*t) d]
    ring
  have tail : 16*Real.log 4+1 ≤ (16*Real.log 4+1)*L^(p+2*t+d) := by
    have h := Real.one_le_rpow hL (show 0 ≤ p+2*t+d by linarith)
    simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ 16*Real.log 4+1 by positivity)
  unfold unitFee
  linarith only [product',tail]

/-- The polylogarithms in the error and cutoff consume 3δ in the rank
exponent. A moderate hit of reciprocal size L^u consumes 2u. -/
theorem unitFee_moderate (b : ℕ) {L P e A B E σ u δ : ℝ}
    (hL : 1 ≤ L) (hP : 0 ≤ P) (he : 0 < e) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hσ : 0 ≤ σ) (hu : 0 ≤ u) (hδ : 0 < δ)
    (receiver : P ≤ A*L^(2+σ)) (cutoff : (b:ℝ)+1 ≤ B*(1+Real.log L))
    (err : 1/e ≤ E*(1+Real.log L)*L^u) :
    unitFee b P e ≤
      (16*(B*(1+1/δ))*(2+9*A*(E*(1+1/δ))^2)+(16*Real.log 4+1))*L^(2+σ+2*u+3*δ) := by
  have pos : 0 < L := by linarith
  have logcap := one_add_log_le hL hδ
  have k : 0 ≤ 1+1/δ := by positivity
  have cut : (b:ℝ)+1 ≤ (B*(1+1/δ))*L^δ := by
    exact cutoff.trans ((mul_le_mul_of_nonneg_left logcap hB).trans_eq (by ring))
  have accuracy : 1/e ≤ (E*(1+1/δ))*L^(u+δ) := by
    refine err.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left logcap hE)
      (Real.rpow_nonneg pos.le u)).trans_eq ?_)
    rw [Real.rpow_add pos u δ]
    ring
  have payment := unitFee_power b hL hP he hA (mul_nonneg hB k) (mul_nonneg hE k)
    (show 0 ≤ 2+σ by linarith) (show 0≤u+δ by linarith) hδ.le receiver cut accuracy
  rwa [show 2+σ+2*(u+δ)+δ = 2+σ+2*u+3*δ by ring] at payment

end R3.ModeratePhysicalPrice
