import Favard.JumpMomentWindow
import Favard.SignedShortScale
import Favard.SignedTripleMainDecay
import Favard.SignedLongShellDecay

/-! The signed shell third moment in the normalization of the block jump test. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard
open TripleGeometry TriplePatterns SignedTripleMain

private theorem jumpShellMean_step_eq (i : ℕ) {a : ℝ} (ha : 0 < a) :
    jumpShellMean a (fun t x => |blockJump i 1 t x|^3) =
      (∫ t in Ioc (1/2+a) (1/2+2*a), ∫ x, |signedChange i t x|^3)/a := by
  unfold jumpShellMean
  rw [intervalIntegral.integral_of_le (by linarith)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht₀ : 0 ≤ t := by linarith [ht.1]
  exact integral_blockJumpThird_hull ht₀ i 1

/-- The separated chart estimate on the signed angular shell gives the
one-step third moment throughout each fixed polynomial window. -/
theorem shellStepThirdMoment_of_long_chart_decay
    (hLong : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, (n:ℝ)⁻¹ ≤ a →
      a ≤ 1/32 → a ≤ 1/(14*(4:ℝ)^signedShellBlockLength (1/4096)) →
      ∀ j s : ℕ, signedShortDepth n ≤ s → ∀ e f h : Bool,
        (e = false ∨ h = false) →
        |signedLongPatternMean j s (signedAngularWeight a) e f h| ≤
          C*a⁻¹^2*(4:ℝ)^(-(s:ℝ)/512)) : shellStepThirdMoment := by
  obtain ⟨C,hC,hlong⟩ := hLong
  intro γ hγ _
  obtain ⟨M,hM,N,hShort⟩ := signedShortScale_angular γ hγ
  let K := max (48+48*C) (16000000*M)
  have hK : 0 < K := (show 0 < 48+48*C by positivity).trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  let A : ℝ := 1/(14*(4:ℝ)^signedShellBlockLength (1/4096))
  have hA : 0 < A := by unfold A; positivity
  have hPow := (tendsto_rpow_neg_atTop hγ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcut : 0 < min (1/32:ℝ) A := lt_min (by norm_num) hA
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_ge_atTop N, hPow.eventually_lt_const hcut]
    with n hn hN hnCut
  intro a haLower haUpper i hi
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hnR
  have ha : 0 < a := (Real.rpow_pos_of_pos hn₀ _).trans_le haLower
  have haInv : (n:ℝ)⁻¹ ≤ a := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hγ])).trans haLower
  have haCut : a ≤ min (1/32:ℝ) A := haUpper.trans hnCut.le
  have ha32 : a ≤ 1/32 := haCut.trans (min_le_left _ _)
  have haA : a ≤ A := haCut.trans (min_le_right _ _)
  have hS : 8192*Real.log (n:ℝ)/Real.log 4 ≤ (signedShortDepth n:ℝ) := by
    simpa only [signedShortDepth, mul_div_assoc] using
      (Nat.le_ceil (8192*(Real.log (n:ℝ)/Real.log 4)))
  have htilt (z : ℝ) (_ : z ∈ Icc (1/3:ℝ) (1/2)) (hw : signedAngularWeight a z ≠ 0) :
      tilt (bandSlope z) ≤ 3*a :=
    (signedAngularWeight_active_tilt ha (ha32.trans (by norm_num)) hw).2.2.2
  have hshort (z : ℝ) (hz : z ∈ enlargedShell a) (hw : signedAngularWeight a z ≠ 0) :
      ∀ x, Z (min i (signedShortDepth n)) (bandSlope z) x ≤ M :=
    hShort n hN _ (min_le_right _ _) a haUpper _ htilt z (enlargedShell_sub ha.le ha32 hz) hw
  rw [jumpShellMean_step_eq i ha]
  refine (shellMoment_le_from_chart_decay n i (signedShortDepth n) (by omega) hi.le
    ha ha32 haInv hS hM hC hshort (hlong n hn a haInv ha32 haA)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le)
    (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The actual one-step third moment over the polynomial angular windows. -/
theorem shellStepThirdMoment_actual : shellStepThirdMoment :=
  shellStepThirdMoment_of_long_chart_decay signedLongPattern_shell_decay

end Favard

#print axioms Favard.shellStepThirdMoment_actual
