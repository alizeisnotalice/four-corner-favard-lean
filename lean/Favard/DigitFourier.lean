import Favard.Orthogonality

/-! Orthogonality, differentiated period energy and truncation for the
Fourier transform of the finite Cantor difference law. -/
noncomputable section
open MeasureTheory Complex Finset
namespace Favard

def phaseRate (x : ℝ) : ℂ := ((-2*Real.pi*x : ℝ):ℂ)*I
def fourierAtom (x s : ℝ) := Complex.exp (phaseRate x * s)
def digitFourier (k : ℕ) (s : ℝ) : ℂ :=
  ∑ w, (diffPrefixWeight k w : ℂ) * fourierAtom (diffPrefixCenter k w) s

theorem norm_fourierAtom (x s : ℝ) : ‖fourierAtom x s‖ = 1 := by
  rw [fourierAtom, Complex.norm_exp]
  simp [phaseRate, Complex.mul_re]

theorem fourierAtom_add (x y s : ℝ) : fourierAtom (x+y) s = fourierAtom x s * fourierAtom y s := by
  unfold fourierAtom phaseRate
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem diffPrefixCenter_succ (k : ℕ) (w : DiffWord k) (d : Fin 3) :
    diffPrefixCenter (k+1) (w,d) = diffPrefixCenter k w +
      3*((d.val:ℝ)-1)*(4:ℝ)⁻¹^(k+1) := by
  simp only [diffPrefixCenter, diffPrefixCode, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_one, pow_succ]
  ring

theorem abs_diffPrefixCenter_le (k : ℕ) (w : DiffWord k) :
    |diffPrefixCenter k w| ≤ 1 - (4:ℝ)⁻¹^k := by
  induction k with
  | zero => simp [diffPrefixCenter, diffPrefixCode]
  | succ k ih =>
    rcases w with ⟨w,d⟩
    rw [diffPrefixCenter_succ]
    have hd : |(d.val:ℝ)-1| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) d.val],
        by have h : (d.val:ℝ) ≤ 2 := by exact_mod_cast (show d.val ≤ 2 by omega)
           linarith⟩
    calc
      _ ≤ |diffPrefixCenter k w| + |3*((d.val:ℝ)-1)*(4:ℝ)⁻¹^(k+1)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_of_pos (by positivity :
          (0:ℝ) < (4:ℝ)⁻¹^(k+1)), pow_succ]
        linarith only [ih w, mul_le_mul_of_nonneg_right hd (show 0 ≤ (4:ℝ)⁻¹^k by positivity)]

private theorem weightedChar_eq (k : ℕ) (w : DiffWord k) :
    phaseRate (diffPrefixCenter k w) = charRate ((4:ℝ)^k) (-3*diffPrefixCode k w) := by
  unfold phaseRate diffPrefixCenter charRate
  push_cast
  rw [inv_pow]
  ring

theorem digitFourier_eq_period (k : ℕ) : digitFourier k =
    trigSum ((4:ℝ)^k) (fun w => -3*diffPrefixCode k w) (fun w => (diffPrefixWeight k w : ℂ)) := by
  funext s
  simp only [digitFourier, trigSum, fourierAtom, periodChar, weightedChar_eq]

private theorem codeFreq_inj (k : ℕ) : Function.Injective (fun w => -3*diffPrefixCode k w) := by
  intro w v h
  exact diffPrefixCode_injective k (by change -3 * _ = -3 * _ at h; omega)

theorem digitFourier_period_energy (k : ℕ) :
    (∫ s in (0:ℝ)..(4:ℝ)^k, ‖digitFourier k s‖^2) = (4:ℝ)^k*(3/8:ℝ)^k := by
  rw [digitFourier_eq_period, trigSum_period_l2 (by positivity) (codeFreq_inj k)]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (diffPrefixWeight_nonneg _ _),
    diffPrefixWeight_sq_sum]

theorem digitFourier_hasDerivAt (k : ℕ) (s : ℝ) :
    HasDerivAt (digitFourier k)
      (trigSum ((4:ℝ)^k) (fun w => -3*diffPrefixCode k w)
        (fun w => (diffPrefixWeight k w : ℂ)*phaseRate (diffPrefixCenter k w)) s) s := by
  unfold digitFourier trigSum
  apply HasDerivAt.fun_sum
  intro w _
  let c := phaseRate (diffPrefixCenter k w)
  have hd : HasDerivAt (fun y : ℝ => Complex.exp (c*y)) (Complex.exp (c*s)*c) s := by
    simpa using! ((Complex.hasDerivAt_exp _).comp (s:ℂ) ((hasDerivAt_id (s:ℂ)).const_mul c)).comp_ofReal
  convert! hd.const_mul (diffPrefixWeight k w : ℂ) using 1
  dsimp [c,periodChar]
  rw [← weightedChar_eq]
  ring

theorem digitFourier_deriv_period_energy (k : ℕ) :
    (∫ s in (0:ℝ)..(4:ℝ)^k, ‖deriv (digitFourier k) s‖^2) ≤
      (2*Real.pi)^2 * ((4:ℝ)^k*(3/8:ℝ)^k) := by
  simp_rw [(digitFourier_hasDerivAt k _).deriv]
  rw [trigSum_period_l2 (by positivity) (codeFreq_inj k), ← diffPrefixWeight_sq_sum,
    show (2*Real.pi)^2 * ((4:ℝ)^k * ∑ w, (diffPrefixWeight k w)^2) =
      (4:ℝ)^k * ((2*Real.pi)^2 * ∑ w, (diffPrefixWeight k w)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  have hc : |diffPrefixCenter k w| ≤ 1 :=
    (abs_diffPrefixCenter_le k w).trans (sub_le_self _ (by positivity))
  have hp : ‖phaseRate (diffPrefixCenter k w)‖ ≤ 2*Real.pi := by
    simp [phaseRate, abs_of_nonneg Real.pi_pos.le]
    nlinarith [mul_le_mul_of_nonneg_left hc Real.pi_pos.le]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (diffPrefixWeight_nonneg k w),
    mul_comm ((2*Real.pi)^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _)

theorem digitFourier_succ_norm_le (k : ℕ) (s : ℝ) :
    ‖digitFourier (k+1) s‖ ≤ ‖digitFourier k s‖ := by
  let F := ∑ d : Fin 3, (diffDigitWeight d : ℂ)*fourierAtom (3*((d.val:ℝ)-1)*(4:ℝ)⁻¹^(k+1)) s
  have he : digitFourier (k+1) s = digitFourier k s * F := by
    change (∑ a : DiffWord k × Fin 3, (diffPrefixWeight (k+1) a : ℂ)*_) = _
    rw [Fintype.sum_prod_type]
    unfold digitFourier
    rw [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    rw [diffPrefixWeight, diffPrefixCenter_succ, fourierAtom_add, Complex.ofReal_mul]
    ring
  have hF : ‖F‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul, norm_fourierAtom, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num [Fin.sum_univ_succ, diffDigitWeight]
  rw [he, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hF

theorem digitFourier_truncate {j k : ℕ} (hjk : j ≤ k) (s : ℝ) :
    ‖digitFourier k s‖ ≤ ‖digitFourier j s‖ :=
  (show Antitone (fun i => ‖digitFourier i s‖) from antitone_nat_of_succ_le (fun i => digitFourier_succ_norm_le i s)) hjk

end Favard
