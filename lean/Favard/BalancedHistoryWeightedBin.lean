import Favard.TiltedPositiveAngularSpatial
import Favard.RelativeSpatialSobolev

/-! Weighted prefix averaging and the short square estimate on one frozen bin. -/
noncomputable section
open Set Finset MeasureTheory
namespace Favard.BalancedSchedule

/-- The weighted signed Cauchy bound needed for an increment. The nonnegative
weighted Jensen theorem also applies to a bin whose total active weight is zero. -/
theorem history_weighted_sq_le {ι : Type*} (S : Finset ι) (w F : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * F i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * F i^2 := by
  have htri : |∑ i ∈ S, w i * F i| ≤ ∑ i ∈ S, w i * |F i| := by
    apply (abs_sum_le_sum_abs _ _).trans_eq
    exact sum_congr rfl (fun i hi => by rw [abs_mul, abs_of_nonneg (hw i hi)])
  have hj := TiltedPositiveAngular.weighted_pow_le (S:=S) (r:=2) (by norm_num)
    w (fun i => |F i|) hw (fun i _ => abs_nonneg _)
  simpa only [sq_abs, Nat.reduceSub, pow_one] using
    (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans hj

/-- A normalized signed prefix average with an affine evaluation on each
prefix. Nonuniform path weights are retained in the integral and cancel
against the same total weight used in the active-mass comparison. -/
theorem history_weighted_affine_bin_square {ι : Type*} (S : Finset ι) (I : Set ℝ)
    (hI : MeasurableSet I) (w u v : ι → ℝ) (D G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    {C r : ℝ} (_hC : 0 ≤ C) (hr : 0 ≤ r) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hD : ∀ z ∈ I, 0 < D z) (hmass : ∀ z ∈ I, (∑ i ∈ S, w i) ≤ C*D z)
    (hjac : ∀ i ∈ S, u i ≠ 0 ∧ |u i|⁻¹ ≤ r)
    (hrep : ∀ z ∈ I, G z = (∑ i ∈ S, w i * F z (u i*z+v i))/D z)
    (hGi : IntegrableOn (fun z => G z^2) I)
    {M : ℝ → ℝ} (hM : Integrable M) (hM₀ : ∀ x, 0 ≤ M x)
    (hpoint : ∀ z ∈ I, ∀ x, F z x^2 ≤ M x) :
    (∫ z in I, G z^2) ≤ C^2*r*(∫ x, M x) := by
  let W := ∑ i ∈ S, w i
  have hW : 0 ≤ W := sum_nonneg hw
  have hR : 0 ≤ r*(∫ x, M x) := mul_nonneg hr (integral_nonneg hM₀)
  by_cases hzero : W = 0
  · have hw₀ (i : ι) (hi : i ∈ S) : w i = 0 :=
      le_antisymm ((single_le_sum hw hi : w i ≤ W).trans_eq hzero) (hw i hi)
    have he : (∫ z in I, G z^2) = ∫ z in I, (0:ℝ) := by
      apply setIntegral_congr_fun hI
      intro z hz
      change G z^2 = 0
      rw [hrep z hz, sum_eq_zero (fun i hi => by simp [hw₀ i hi]), zero_div, zero_pow (by norm_num)]
    rw [he, integral_zero]
    rw [mul_assoc]
    positivity
  have hWp : 0 < W := lt_of_le_of_ne hW (Ne.symm hzero)
  let H (i : ι) (z : ℝ) := M (u i*z+v i)
  have hHi (i : ι) (hi : i ∈ S) : IntegrableOn (H i) I :=
    (TiltedPositiveAngular.integral_affine_le hM hM₀ (hjac i hi).1 (v i) I).1
  have hHB (i : ι) (hi : i ∈ S) : (∫ z in I, H i z) ≤ r*(∫ x, M x) :=
    ((TiltedPositiveAngular.integral_affine_le hM hM₀ (hjac i hi).1 (v i) I).2).trans
      (mul_le_mul_of_nonneg_right (hjac i hi).2 (integral_nonneg hM₀))
  have hsum : IntegrableOn (fun z => ∑ i ∈ S, w i*H i z) I :=
    integrable_finsetSum S (fun i hi => (hHi i hi).const_mul _)
  calc
    _ ≤ ∫ z in I, (C^2/W) * ∑ i ∈ S, w i*H i z := by
      apply setIntegral_mono_on hGi (hsum.const_mul _) hI
      intro z hz
      have hj := history_weighted_sq_le S w (fun i => F z (u i*z+v i)) hw
      have hA : (W/D z)^2 ≤ C^2 := by
        apply pow_le_pow_left₀ (div_nonneg hW (hD z hz).le) ((div_le_iff₀ (hD z hz)).mpr (hmass z hz))
      have hsum' : (∑ i ∈ S, w i*F z (u i*z+v i)^2) ≤ ∑ i ∈ S, w i*H i z :=
        sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpoint z hz _) (hw i hi))
      have hP : 0 ≤ ∑ i ∈ S, w i*H i z := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hM₀ _)
      rw [hrep z hz, div_pow]
      calc
        _ ≤ (W*∑ i ∈ S, w i*H i z)/(D z)^2 :=
          div_le_div_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_left hsum' hW)) (sq_nonneg _)
        _ = (W/D z)^2*((∑ i ∈ S, w i*H i z)/W) := by
          field_simp [(hD z hz).ne',hWp.ne']
        _ ≤ C^2*((∑ i ∈ S, w i*H i z)/W) :=
          mul_le_mul_of_nonneg_right hA (div_nonneg hP hW)
        _ = _ := by ring
    _ = (C^2/W)*∑ i ∈ S, w i*(∫ z in I, H i z) := by
      rw [integral_const_mul, integral_finsetSum S (fun i hi => (hHi i hi).const_mul _)]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [integral_const_mul]
    _ ≤ (C^2/W)*∑ i ∈ S, w i*(r*(∫ x, M x)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hHB i hi) (hw i hi)) (by positivity)
    _ = _ := by rw [← sum_mul]; change (C^2/W)*(W*(r*(∫ x, M x))) = _; field_simp [hWp.ne']

/-- The angular-bin Sobolev step with arbitrary finite nonnegative path
weights. The hypotheses identify the active mass, affine prefix coordinates,
and the two spatial energies of the tilted suffix increment. -/
theorem history_weighted_sobolev_bin_square {ι : Type*} (S : Finset ι) {a b : ℝ}
    (hab : a < b) (w u v : ι → ℝ) (D G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hD : ∀ z ∈ Icc a b, 0 < D z) (hmass : ∀ z ∈ Icc a b, (∑ i ∈ S, w i) ≤ C*D z)
    (hjac : ∀ i ∈ S, u i ≠ 0 ∧ |u i|⁻¹ ≤ r)
    (hrep : ∀ z ∈ Icc a b, G z = (∑ i ∈ S, w i * F z (u i*z+v i))/D z)
    (hGi : IntegrableOn (fun z => G z^2) (Icc a b))
    (hlip : ∀ x, ∃ K : NNReal, LipschitzWith K (fun z => F z x))
    (h0 : Integrable (fun x => ∫ z in Icc a b, F z x^2))
    (h1 : Integrable (fun x => ∫ z in Icc a b, (deriv (fun t => F t x) z)^2)) :
    (∫ z in Icc a b, G z^2) ≤ C^2*r*((2/(b-a))*(∫ x, ∫ z in Icc a b, F z x^2) +
      (2*(b-a))*(∫ x, ∫ z in Icc a b, (deriv (fun t => F t x) z)^2)) := by
  let E (x : ℝ) := ∫ z in Icc a b, F z x^2
  let E' (x : ℝ) := ∫ z in Icc a b, (deriv (fun t => F t x) z)^2
  let M (x : ℝ) := (2/(b-a))*E x+(2*(b-a))*E' x
  have hpos : 0 < b-a := sub_pos.mpr hab
  have hM : Integrable M := (h0.const_mul _).add (h1.const_mul _)
  have hM₀ (x : ℝ) : 0 ≤ M x := by
    have hE : 0 ≤ E x := integral_nonneg fun _ => sq_nonneg _
    have hE' : 0 ≤ E' x := integral_nonneg fun _ => sq_nonneg _
    dsimp only [M]
    positivity
  have hMbound (z : ℝ) (hz : z ∈ Icc a b) (x : ℝ) : F z x^2 ≤ M x := by
    obtain ⟨K,hK⟩ := hlip x
    have h := relative_bin_sobolev hK hab hz
    change (b-a)*F z x^2 ≤ 2*E x+2*(b-a)^2*E' x at h
    have h' := (le_div_iff₀ hpos).mpr (show F z x^2 * (b-a) ≤ _ by simpa only [mul_comm] using h)
    refine h'.trans_eq ?_
    dsimp only [M]
    field_simp
  have h := history_weighted_affine_bin_square S (Icc a b) measurableSet_Icc w u v D G F
    hC hr hw hD hmass hjac hrep hGi hM hM₀ hMbound
  simpa only [M, integral_add (h0.const_mul _) (h1.const_mul _), integral_const_mul, E, E'] using h

end Favard.BalancedSchedule
