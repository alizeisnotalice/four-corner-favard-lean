import Favard.RelativeFourierProduct

/-! Cubic Fourier mass of two projected independent Cantor coordinates. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- Modulus of the finite one-coordinate Cantor Fourier polynomial. -/
def cubicCoord : ℕ → ℝ → ℝ
  | 0, _ => 1
  | b+1, s => cubicCoord b s * |Real.cos (3*Real.pi*(s/(4:ℝ)^(b+1)))|

def cubicProjection (b : ℕ) (z s : ℝ) := cubicCoord b ((1-z)*s)*cubicCoord b (z*s)

theorem cubicCoord_nonneg (b : ℕ) (s : ℝ) : 0 ≤ cubicCoord b s := by
  induction b with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg ih (abs_nonneg _)

theorem cubicCoord_truncate {j b : ℕ} (h : j ≤ b) (s : ℝ) : cubicCoord b s ≤ cubicCoord j s := by
  refine (antitone_nat_of_succ_le (f := fun b => cubicCoord b s) ?_) h
  intro k
  exact mul_le_of_le_one_right (cubicCoord_nonneg _ _) (Real.abs_cos_le_one _)

theorem cubicCoord_continuous (b : ℕ) : Continuous (cubicCoord b) := by
  induction b with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul (by fun_prop)

theorem cubicCoord_neg (b : ℕ) (s : ℝ) : cubicCoord b (-s) = cubicCoord b s := by
  induction b with
  | zero => rfl
  | succ k ih => simp only [cubicCoord,ih,neg_div,mul_neg,Real.cos_neg]

theorem cubicProjection_continuous (b : ℕ) : Continuous (cubicProjection b).uncurry :=
  ((cubicCoord_continuous b).comp ((continuous_const.sub continuous_fst).mul continuous_snd)).mul
    ((cubicCoord_continuous b).comp (continuous_fst.mul continuous_snd))

theorem cubicProjection_nonneg (b : ℕ) (z s : ℝ) : 0 ≤ cubicProjection b z s :=
  mul_nonneg (cubicCoord_nonneg _ _) (cubicCoord_nonneg _ _)

theorem cubicProjection_le_one (b : ℕ) (z s : ℝ) : cubicProjection b z s ≤ 1 :=
  (mul_le_of_le_one_right (cubicCoord_nonneg _ _) (cubicCoord_truncate (Nat.zero_le b) _)).trans
    (cubicCoord_truncate (Nat.zero_le b) _)

theorem cubicProjection_neg (b : ℕ) (z s : ℝ) : cubicProjection b z (-s) = cubicProjection b z s := by
  simp only [cubicProjection,mul_neg,cubicCoord_neg]

theorem cubicCoord_sq_eq (b : ℕ) (s : ℝ) : (cubicCoord b s ^ 2 : ℂ) = digitFourier b s := by
  induction b with
  | zero =>
    have hc : Fintype.card (DiffWord 0) = 1 := by change Fintype.card Unit = 1; simp
    simp [cubicCoord,digitFourier,fourierAtom,phaseRate,diffPrefixWeight,diffPrefixCenter,diffPrefixCode,hc]
  | succ k ih =>
    rw [digitFourier_succ_factor,← ih]
    simp only [cubicCoord,Complex.ofReal_mul,mul_pow,← Complex.ofReal_pow,sq_abs,digitStepFactor]

theorem cubicCoord_sq (b : ℕ) (s : ℝ) : cubicCoord b s ^ 2 = ‖digitFourier b s‖ := by
  rw [← cubicCoord_sq_eq, ← Complex.ofReal_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

private def centerWord : (k : ℕ) → DiffWord k
  | 0 => ()
  | k+1 => (centerWord k,1)

private theorem centerWord_code (k : ℕ) : diffPrefixCode k (centerWord k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [centerWord,diffPrefixCode,ih]

private theorem centerWord_weight (k : ℕ) : diffPrefixWeight k (centerWord k) = (1/2:ℝ)^k := by
  induction k with
  | zero => simp [diffPrefixWeight]
  | succ k ih => simp [centerWord,diffPrefixWeight,ih,diffDigitWeight,pow_succ]

theorem cubicCoord_period_sq (k : ℕ) :
    (∫ s in (0:ℝ)..(4:ℝ)^k, cubicCoord k s^2) = (4:ℝ)^k*(1/2:ℝ)^k := by
  classical
  let T := (4:ℝ)^k
  have hT : 0 < T := by dsimp [T]; positivity
  apply Complex.ofReal_injective
  rw [intervalIntegral.integral_of_le hT.le,← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow,cubicCoord_sq_eq]
  rw [← intervalIntegral.integral_of_le hT.le,digitFourier_eq_period]
  unfold trigSum
  have hin (w : DiffWord k) : Continuous (fun s => (diffPrefixWeight k w : ℂ)*periodChar T (-3*diffPrefixCode k w) s) :=
    continuous_const.mul (continuous_periodChar _ _)
  change (∫ s in (0:ℝ)..T, ∑ w, (diffPrefixWeight k w : ℂ)*periodChar T (-3*diffPrefixCode k w) s) = _
  rw [intervalIntegral.integral_finsetSum (s := univ) (fun w _ => (hin w).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,integral_periodChar hT]
  rw [sum_eq_single (centerWord k)]
  · simp [centerWord_code,centerWord_weight,mul_comm,T]
  · intro w _ hw
    have hn : diffPrefixCode k w ≠ 0 := by
      rw [← centerWord_code k]
      exact (diffPrefixCode_injective k).ne hw
    simp [hn]
  · simp

theorem cubicCoord_band_moments {j b : ℕ} (hjb : j ≤ b) {S : ℝ} (hS : (4:ℝ)^j ≤ S) (a : ℝ) :
    (∫ s in a..a+S, cubicCoord b s^2) ≤ 2*S*(1/2:ℝ)^j ∧
    (∫ s in a..a+S, cubicCoord b s^4) ≤ 2*S*(3/8:ℝ)^j := by
  have hT : (0:ℝ) < 4^j := by positivity
  have hab : a ≤ a+S := by linarith
  have hmono (n : ℕ) : (∫ s in a..a+S, cubicCoord b s^n) ≤ ∫ s in a..a+S, cubicCoord j s^n :=
    intervalIntegral.integral_mono_on hab (((cubicCoord_continuous b).pow n).intervalIntegrable _ _)
      (((cubicCoord_continuous j).pow n).intervalIntegrable _ _) (fun s _ =>
        pow_le_pow_left₀ (cubicCoord_nonneg _ _) (cubicCoord_truncate hjb _) n)
  have hper : Function.Periodic (digitFourier j) ((4:ℝ)^j) := by
    rw [digitFourier_eq_period]
    exact trigSum_periodic hT.ne' _ _
  have hsqper : Function.Periodic (fun s => cubicCoord j s ^ 2) ((4:ℝ)^j) := fun s => by
    simp only [cubicCoord_sq,hper s]
  have hsq := periodic_integral_le hT hS hsqper ((cubicCoord_continuous j).pow 2) (fun _ => sq_nonneg _) a
  rw [cubicCoord_period_sq] at hsq
  refine ⟨((hmono 2).trans hsq).trans_eq (by field_simp), (hmono 4).trans ?_⟩
  simpa only [show 4=2*2 by decide,pow_mul,cubicCoord_sq] using (digitFourier_band_energy j hS a).1

def cubicWeight (s : ℝ) : ℝ := (1+|s|)^(1/16:ℝ)
def cubicCutoff (b : ℕ) : ℝ := 8*(4:ℝ)^((33/32:ℝ)*(b:ℝ))

end Favard
