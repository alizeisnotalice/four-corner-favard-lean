import Favard.SignedChangeAngularQuadratic
import Favard.SignedSlopeTransport

/-! Transfer the angular covariance estimate to actual consecutive blocks on
the physical slope shell. The shell error is integrated before taking absolute
values. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Favard

set_option maxHeartbeats 1200000

private def blockChangeCoefficient (k i : ℕ) : ℝ := if k ≤ i then 1 else 0

private theorem blockChangeCoefficient_sq_sum (k L : ℕ) :
    (∑ i ∈ Finset.range (k+L), (blockChangeCoefficient k i)^2) = (L:ℝ) := by
  rw [Finset.sum_range_add]
  have h₀ : (∑ i ∈ Finset.range k, (blockChangeCoefficient k i)^2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [blockChangeCoefficient, not_le_of_gt (Finset.mem_range.mp hi)]
  have h₁ (i : ℕ) : (blockChangeCoefficient k (k+i))^2 = 1 := by
    simp [blockChangeCoefficient]
  rw [h₀]
  simp [h₁]

private theorem blockChangeCoefficient_change_sum (k L : ℕ) (t x : ℝ) :
    (∑ i ∈ Finset.range (k+L), blockChangeCoefficient k i*signedChange i t x) =
      Z (k+L) t x-Z k t x := by
  rw [Finset.sum_range_add,change_block_sum]
  have h₀ : (∑ i ∈ Finset.range k, blockChangeCoefficient k i*signedChange i t x) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [blockChangeCoefficient, not_le_of_gt (Finset.mem_range.mp hi)]
  have h₁ (i : ℕ) : blockChangeCoefficient k (k+i) = 1 := by simp [blockChangeCoefficient]
  rw [h₀]
  simp [h₁]

/-- The second moment of any consecutive block on the physical h shell.
The error is uniform in the starting depth. -/
theorem physicalShell_changeBlock_moment_error (k L : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8) :
    |(∫ t in (1/2+a)..(1/2+2*a), ∫ x, (Z (k+L) t x-Z k t x)^2) -
      2*(L:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), tilt t)| ≤ 1900000000*(L:ℝ)*a^3 := by
  obtain ⟨u,v,hu,hu₁,huv,hvu,hua,hw,hLip,hT⟩ := physicalShell_tilt_transport ha ha'
  let W := signedSlopeWeight
  let B (t : ℝ) := ∫ x, (Z (k+L) t x-Z k t x)^2
  let P := Ioc u v
  let S := Ioc (1/2+a) (1/2+2*a)
  have hT' (F : ℝ → ℝ) : (∫ t in S, F t) = 4*(∫ p in P, W p*F (signedSlope p)) := by
    have h := hT F
    change (∫ t in S, F t)/a = 4*u/a*((∫ p in P, W p*F (signedSlope p))/u) at h
    have hf : 4*u/a*((∫ p in P, W p*F (signedSlope p))/u) =
        (4*(∫ p in P, W p*F (signedSlope p)))/a := by field_simp
    rw [hf] at h
    exact (div_left_inj₀ ha.ne').mp h
  have hwdiag : (∫ p in P, 2*p*W p) = 2*(∫ p in P, W p*tilt (signedSlope p)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro p hp
    have hspec := signedSlope_spec (hu.le.trans hp.1.le) (by linarith only [hp.2,hvu,hu₁])
    change 2*p*W p = 2*(W p*tilt (signedSlope p))
    rw [hspec.2.2]
    ring
  have h := angularSignedChange_quadratic_bound (k+L) (blockChangeCoefficient k)
    hu hu₁ le_rfl huv hvu measurable_signedSlopeWeight hw hLip
  simp only [blockChangeCoefficient_change_sum,blockChangeCoefficient_sq_sum] at h
  change |(∫ p in P, W p*B (signedSlope p))/u -
      ((∫ p in P, 2*p*W p)/u)*(L:ℝ)| ≤ 475000000*u^2*(L:ℝ) at h
  rw [hwdiag] at h
  have hdiag : (2*(∫ p in P, W p*tilt (signedSlope p)))/u*(L:ℝ) =
      (2*(L:ℝ)*(∫ p in P, W p*tilt (signedSlope p)))/u := by ring
  rw [hdiag,← sub_div,abs_div,abs_of_pos hu,div_le_iff₀ hu] at h
  rw [intervalIntegral.integral_of_le (show 1/2+a≤1/2+2*a by linarith),
    intervalIntegral.integral_of_le (show 1/2+a≤1/2+2*a by linarith)]
  change |(∫ t in S, B t)-2*(L:ℝ)*(∫ t in S, tilt t)| ≤ _
  rw [hT' B,hT' tilt]
  rw [show 4*(∫ p in P, W p*B (signedSlope p)) -
      2*(L:ℝ)*(4*(∫ p in P, W p*tilt (signedSlope p))) =
      4*((∫ p in P, W p*B (signedSlope p)) -
        2*(L:ℝ)*(∫ p in P, W p*tilt (signedSlope p))) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  calc
    _ ≤ 4*(475000000*u^2*(L:ℝ)*u) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 1900000000*(L:ℝ)*u^3 := by ring
    _ ≤ _ := by gcongr

/-- Physical-shell second moment for a delayed count with a truncated lookback. -/
theorem physicalShell_changeBlock_delayed_moment_error (k r : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8) :
    |(∫ t in (1/2+a)..(1/2+2*a), ∫ x, (Z k t x-Z (k-r) t x)^2) -
      2*(((min k r : ℕ):ℝ))*(∫ t in (1/2+a)..(1/2+2*a), tilt t)| ≤
      1900000000*(r:ℝ)*a^3 := by
  have hidx : k-r+min k r = k := by
    simp only [min_def]
    split <;> omega
  have h := physicalShell_changeBlock_moment_error (k-r) (min k r) ha ha'
  rw [hidx] at h
  exact h.trans (by gcongr; exact_mod_cast min_le_right k r)

/-- The delay convention used in the weighted variance argument. -/
theorem physicalShell_changeBlock_doubleDelayed_moment_error (k d : ℕ) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/8) :
    |(∫ t in (1/2+a)..(1/2+2*a), ∫ x, (Z k t x-Z (k-2*d) t x)^2) -
      2*(((min k (2*d) : ℕ):ℝ))*(∫ t in (1/2+a)..(1/2+2*a), tilt t)| ≤
      3800000000*(d:ℝ)*a^3 := by
  have h := physicalShell_changeBlock_delayed_moment_error k (2*d) ha ha'
  convert h using 1
  push_cast
  ring

end Favard
