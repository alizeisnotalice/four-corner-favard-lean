import Favard.LaggedGeometry

/-! Affine slopes and the forced extreme transitions of lagged paths. -/

noncomputable section
namespace Favard

abbrev LaggedPathDigits := ℕ → DifferenceDigit × DifferenceDigit

/-- Initial signed digit in the second string, and one lagged pair at every step. -/
def laggedPath (U : ℝ) (start : DifferenceDigit) (ds : LaggedPathDigits) : ℕ → ℝ
  | 0 => (5+laggedDigit start)*U-3
  | n+1 => 4*laggedPath U start ds n + U*laggedDigit (ds n).1 + (3-U)*laggedDigit (ds n).2

/-- The original recursion in the spatial coordinate scaled by \(A=1+U\). -/
def laggedScaledOriginal (U : ℝ) (i j : ℕ → DifferenceDigit) : ℕ → ℝ
  | 0 => 5*U-3
  | m+1 => 4*laggedScaledOriginal U i j m + (3-U)*laggedDigit (i m) + 4*U*laggedDigit (j m)

/-- Pointwise version of the reindexing. The last digit of the first string
has not been used in any earlier delayed pair. -/
theorem laggedScaledOriginal_succ (U : ℝ) (i j : ℕ → DifferenceDigit) (m : ℕ) :
    laggedScaledOriginal U i j (m+1) =
      4*laggedPath U (j 0) (fun k => (j (k+1),i k)) m + (3-U)*laggedDigit (i m) := by
  induction m with
  | zero => simp only [laggedScaledOriginal,laggedPath]; ring
  | succ m ih =>
    change 4*laggedScaledOriginal U i j (m+1) + (3-U)*laggedDigit (i (m+1)) +
      4*U*laggedDigit (j (m+1)) =
      4*(4*laggedPath U (j 0) (fun k => (j (k+1),i k)) m +
        U*laggedDigit (j (m+1)) + (3-U)*laggedDigit (i m)) + (3-U)*laggedDigit (i (m+1))
    rw [ih]
    ring

/-- The exact coefficient of \(U\) in the affine path. -/
def laggedPathCoefficient (start : DifferenceDigit) (ds : LaggedPathDigits) : ℕ → ℝ
  | 0 => 5+laggedDigit start
  | n+1 => 4*laggedPathCoefficient start ds n + laggedDigit (ds n).1 - laggedDigit (ds n).2

theorem laggedPath_sub (U W : ℝ) (start : DifferenceDigit) (ds : LaggedPathDigits) (n : ℕ) :
    laggedPath U start ds n - laggedPath W start ds n =
      laggedPathCoefficient start ds n * (U-W) := by
  induction n with
  | zero => simp only [laggedPath,laggedPathCoefficient]; ring
  | succ n ih =>
    simp only [laggedPath,laggedPathCoefficient]
    calc
      _ = 4*(laggedPath U start ds n - laggedPath W start ds n) +
          (laggedDigit (ds n).1 - laggedDigit (ds n).2)*(U-W) := by ring
      _ = _ := by rw [ih]; ring

theorem laggedPathCoefficient_bounds (start : DifferenceDigit) (ds : LaggedPathDigits) (n : ℕ) :
    (10/3)*(4:ℝ)^n + 2/3 ≤ laggedPathCoefficient start ds n ∧
      laggedPathCoefficient start ds n ≤ (20/3)*(4:ℝ)^n - 2/3 := by
  induction n with
  | zero =>
    obtain ⟨ha,hb⟩ := abs_le.mp (laggedDigit_abs_le start)
    simp only [laggedPathCoefficient, pow_zero]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih
    obtain ⟨h1,h2⟩ := abs_le.mp (laggedDigit_abs_le (ds n).1)
    obtain ⟨h3,h4⟩ := abs_le.mp (laggedDigit_abs_le (ds n).2)
    simp only [laggedPathCoefficient, pow_succ]
    constructor <;> linarith

/-- The derivatives in \(z'=U/3\) are between \(10\cdot 4^n\)
and \(20\cdot 4^n\), expressed here as secant inequalities. -/
theorem laggedPath_secant {z w : ℝ} (hzw : w ≤ z) (start : DifferenceDigit) (ds : LaggedPathDigits) (n : ℕ) :
    10*(4:ℝ)^n*(z-w) ≤ laggedPath (3*z) start ds n - laggedPath (3*w) start ds n ∧
      laggedPath (3*z) start ds n - laggedPath (3*w) start ds n ≤ 20*(4:ℝ)^n*(z-w) := by
  obtain ⟨h1,h2⟩ := laggedPathCoefficient_bounds start ds n
  rw [laggedPath_sub]
  have hz : 0 ≤ z-w := sub_nonneg.mpr hzw
  have h3 := mul_le_mul_of_nonneg_right h1 hz
  have h4 := mul_le_mul_of_nonneg_right h2 hz
  constructor <;> nlinarith only [h3,h4,hz]

theorem laggedPath_motion (z w : ℝ) (start : DifferenceDigit) (ds : LaggedPathDigits) (n : ℕ) :
    |laggedPath (3*z) start ds n - laggedPath (3*w) start ds n| ≤ 20*(4:ℝ)^n*|z-w| := by
  obtain ⟨hl,hu⟩ := laggedPathCoefficient_bounds start ds n
  have hC : 0 ≤ laggedPathCoefficient start ds n := by linarith [show 0 ≤ (4:ℝ)^n by positivity]
  rw [laggedPath_sub,abs_mul,abs_of_nonneg hC,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ (3:ℝ) by norm_num)]
  have h := mul_le_mul_of_nonneg_right hu (abs_nonneg (z-w))
  have hA := abs_nonneg (z-w)
  nlinarith only [h,hA]

/-- Motion within a bin at any earlier step up to the last depth. -/
theorem laggedPath_bin_motion {z w : ℝ} (start : DifferenceDigit) (ds : LaggedPathDigits)
    {n m : ℕ} (hn : n ≤ m) (h : |z-w| ≤ 1/((4:ℝ)^m*2048)) :
    |laggedPath (3*z) start ds n - laggedPath (3*w) start ds n| ≤ 20/2048 := by
  refine (laggedPath_motion z w start ds n).trans ?_
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn
  calc
    _ ≤ 20*(4:ℝ)^m*|z-w| := by gcongr
    _ ≤ 20*(4:ℝ)^m*(1/((4:ℝ)^m*2048)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

theorem laggedPath_bin_inner {z w : ℝ} (start : DifferenceDigit) (ds : LaggedPathDigits)
    {n m : ℕ} (hn : n ≤ m) (h : |z-w| ≤ 1/((4:ℝ)^m*2048))
    (hw : |laggedPath (3*w) start ds n| ≤ 21/25) :
    |laggedPath (3*z) start ds n| ≤ 43/50 := by
  have hm := laggedPath_bin_motion start ds hn h
  have ha := abs_add_le (laggedPath (3*z) start ds n - laggedPath (3*w) start ds n)
    (laggedPath (3*w) start ds n)
  rw [sub_add_cancel] at ha
  linarith only [hm,hw,ha]

/-- Bounds on the two initial active branches and the one inactive branch. -/
theorem laggedPath_initial_geometry {U : ℝ} (hU : U ∈ Set.Icc (13821/18432:ℝ) (13827/18432))
    (start : DifferenceDigit) (ds : LaggedPathDigits) :
    (laggedDigit start = 1 → 1 < laggedPath U start ds 0) ∧
    (laggedDigit start ≠ 1 → |laggedPath U start ds 0| ≤ 21/25) := by
  simp only [laggedPath]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    linarith [hU.1]
  · rcases laggedDigit_cases start with hs | hs | hs
    · rw [hs,abs_le]
      constructor <;> linarith [hU.1,hU.2]
    · rw [hs,abs_le]
      constructor <;> linarith [hU.1,hU.2]
    · contradiction

private theorem laggedShift_abs_le {U : ℝ} (hl : 0 ≤ U) (hu : U ≤ 3) (i j : DifferenceDigit) :
    |U*laggedDigit i + (3-U)*laggedDigit j| ≤ 3 := by
  calc
    _ ≤ |U*laggedDigit i|+|(3-U)*laggedDigit j| := abs_add_le _ _
    _ ≤ U*1+(3-U)*1 := by
      simp only [abs_mul,abs_of_nonneg hl,abs_of_nonneg (by linarith : 0 ≤ 3-U)]
      exact add_le_add (mul_le_mul_of_nonneg_left (laggedDigit_abs_le i) hl)
        (mul_le_mul_of_nonneg_left (laggedDigit_abs_le j) (by linarith))
    _ = 3 := by ring

/-- Outside the closed support, the next state is again outside the support. -/
theorem laggedPath_no_return {U x : ℝ} (hl : 0 ≤ U) (hu : U ≤ 3)
    (hx : 1 < |x|) (i j : DifferenceDigit) :
    1 < |4*x+U*laggedDigit i+(3-U)*laggedDigit j| := by
  have h := abs_sub ((4*x)+(U*laggedDigit i+(3-U)*laggedDigit j)) (U*laggedDigit i+(3-U)*laggedDigit j)
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (show 0 ≤ (4:ℝ) by norm_num), ← add_assoc] at h
  linarith only [h,hx,laggedShift_abs_le hl hu i j]

/-- From the positive outer region, the only next digit pair that can stay
in the support is the negative extreme pair. The next state is positive. -/
theorem laggedPath_forced_positive {U x : ℝ} (hl : 7/10 ≤ U) (hu : U ≤ 4/5)
    (hx : 21/25 ≤ x) (i j : DifferenceDigit)
    (hy : |4*x+U*laggedDigit i+(3-U)*laggedDigit j| ≤ 1) :
    laggedDigit i = -1 ∧ laggedDigit j = -1 ∧ 0 ≤ 4*x+U*laggedDigit i+(3-U)*laggedDigit j := by
  obtain ⟨_,hy'⟩ := abs_le.mp hy
  rcases laggedDigit_cases i with hi | hi | hi <;> rcases laggedDigit_cases j with hj | hj | hj <;>
    rw [hi,hj] at hy' ⊢ <;> norm_num at hy' ⊢ <;> linarith

/-- The reflected forced transition from the negative outer region. -/
theorem laggedPath_forced_negative {U x : ℝ} (hl : 7/10 ≤ U) (hu : U ≤ 4/5)
    (hx : x ≤ -(21/25:ℝ)) (i j : DifferenceDigit)
    (hy : |4*x+U*laggedDigit i+(3-U)*laggedDigit j| ≤ 1) :
    laggedDigit i = 1 ∧ laggedDigit j = 1 ∧ 4*x+U*laggedDigit i+(3-U)*laggedDigit j ≤ 0 := by
  obtain ⟨hy',_⟩ := abs_le.mp hy
  rcases laggedDigit_cases i with hi | hi | hi <;> rcases laggedDigit_cases j with hj | hj | hj <;>
    rw [hi,hj] at hy' ⊢ <;> norm_num at hy' ⊢ <;> linarith

end Favard
