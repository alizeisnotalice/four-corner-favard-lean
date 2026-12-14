import Favard.SignedChangeAngular
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.MeanValue

/-! Transport a signed integral from the tilt parameter to the physical slope.
The weight satisfies the same size and Lipschitz bounds on every near-tiling shell. -/

noncomputable section
open MeasureTheory Set
namespace Favard

def signedSlopeWeight (p : ℝ) : ℝ := (3/8)/(1-p)^2

theorem measurable_signedSlopeWeight : Measurable signedSlopeWeight := by
  unfold signedSlopeWeight
  fun_prop

private theorem signedSlope_hasDerivAt {p : ℝ} (h : p < 1) :
    HasDerivAt signedSlope (4*signedSlopeWeight p) p := by
  have hd := ((hasDerivAt_id p).const_add (1/2)).div
    ((hasDerivAt_id p).const_sub 1) (sub_ne_zero.mpr (ne_of_gt h))
  change HasDerivAt signedSlope _ p at hd
  convert hd using 1
  dsimp [signedSlopeWeight]
  ring

private theorem signedSlopeWeight_hasDerivAt {p : ℝ} (h : p < 1) :
    HasDerivAt signedSlopeWeight ((3/4)/(1-p)^3) p := by
  have hd := (hasDerivAt_const p (3/8:ℝ)).div
    (((hasDerivAt_id p).const_sub 1).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt h)))
  change HasDerivAt signedSlopeWeight _ p at hd
  convert hd using 1
  dsimp
  field_simp
  ring

theorem signedSlopeWeight_abs_le_one {p : ℝ} (hp : p ≤ 1/4) :
    |signedSlopeWeight p| ≤ 1 := by
  have hh : 3/4 ≤ 1-p := by linarith
  rw [signedSlopeWeight,abs_of_nonneg (by positivity)]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) hh 2
  exact (div_le_iff₀ (pow_pos (by linarith : 0 < 1-p) _)).mpr (by linarith)

theorem signedSlopeWeight_abs_sub_le {x y : ℝ} (hx : x ≤ 1/4) (hy : y ≤ 1/4) :
    |signedSlopeWeight x-signedSlopeWeight y| ≤ 2*|x-y| := by
  have hd (p : ℝ) (hp : p ∈ Iic (1/4:ℝ)) := signedSlopeWeight_hasDerivAt
    (show p < 1 by linarith [mem_Iic.mp hp])
  have hb (p : ℝ) (hp : p ∈ Iic (1/4:ℝ)) : ‖deriv signedSlopeWeight p‖ ≤ 2 := by
    have hh : 3/4 ≤ 1-p := by linarith [mem_Iic.mp hp]
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) hh 3
    have hp₁ : 0 < 1-p := by linarith
    rw [(hd p hp).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (pow_pos hp₁ _)).mpr (by linarith)
  simpa only [Real.norm_eq_abs] using
    (convex_Iic (1/4:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun p hp => (hd p hp).differentiableAt) hb hy hx

theorem signedSlope_integral_transport {u v : ℝ} (huv : u ≤ v) (hv : v < 1)
    (F : ℝ → ℝ) :
    (∫ t in Ioc (signedSlope u) (signedSlope v), F t) =
      4*(∫ p in Ioc u v, signedSlopeWeight p*F (signedSlope p)) := by
  have hd (p : ℝ) (hp : p ∈ Icc u v) := signedSlope_hasDerivAt (hp.2.trans_lt hv)
  have hm : StrictMonoOn signedSlope (Icc u v) := by
    intro x hx y hy hxy
    unfold signedSlope
    rw [div_lt_div_iff₀ (sub_pos.mpr (hx.2.trans_lt hv)) (sub_pos.mpr (hy.2.trans_lt hv))]
    linarith only [hxy]
  have hs := (show ContinuousOn signedSlope (Icc u v) from
    fun p hp => (hd p hp).continuousAt.continuousWithinAt).image_Ioc_of_strictMonoOn huv hm
  rw [← hs, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc
    (fun p hp => (hd p (Ioc_subset_Icc_self hp)).hasDerivWithinAt)
    (hm.monotoneOn.mono Ioc_subset_Icc_self) F, ← integral_const_mul]
  simp only [smul_eq_mul,mul_assoc]

private theorem signedSlope_tilt_inv {t : ℝ} (ht : 0 ≤ t) : signedSlope (tilt t) = t := by
  have h : 1+t ≠ 0 := by linarith
  have hd : 1-(t-1/2)/(1+t) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos,div_lt_iff₀ (by linarith : 0<1+t),one_mul]
    linarith
  unfold signedSlope tilt
  apply (div_eq_iff hd).mpr
  field_simp [h]
  ring

/-- For each h-shell the same real weight works simultaneously for every
signed integrand. The tilt interval is contained in the corresponding p-shell. -/
theorem physicalShell_tilt_transport {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8) :
    ∃ u v : ℝ, 0<u ∧ u≤1/8 ∧ u≤v ∧ v≤2*u ∧ u≤a ∧
      (∀ p ∈ Ioc u v, |signedSlopeWeight p|≤1) ∧
      (∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v,
        |signedSlopeWeight x-signedSlopeWeight y|≤|x-y|/u) ∧
      ∀ F : ℝ → ℝ,
        (∫ t in Ioc (1/2+a) (1/2+2*a), F t)/a =
        (4*u/a)*((∫ p in Ioc u v, signedSlopeWeight p*F (signedSlope p))/u) := by
  let u := tilt (1/2+a)
  let v := tilt (1/2+2*a)
  have hu : u = a/(3/2+a) := by unfold u tilt; congr 1 <;> ring
  have hv : v = 2*a/(3/2+2*a) := by unfold v tilt; congr 1 <;> ring
  have huv : u≤v := by
    rw [hu,hv,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [ha]
  have hvu : v≤2*u := by
    rw [hu,hv,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    exact div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)
  have hupos : 0<u := by rw [hu]; positivity
  have hua : u≤a := by rw [hu,div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg a]
  have hu₁ := hua.trans ha'
  have hv₁ : v≤1/4 := by linarith only [hvu,hu₁]
  refine ⟨u,v,hupos,hu₁,huv,hvu,hua,fun p hp => signedSlopeWeight_abs_le_one (hp.2.trans hv₁),?_,?_⟩
  · intro x hx y hy
    refine (signedSlopeWeight_abs_sub_le (hx.2.trans hv₁) (hy.2.trans hv₁)).trans ?_
    rw [le_div_iff₀ hupos]
    nlinarith [mul_nonneg (abs_nonneg (x-y)) (show 0≤1-2*u by linarith)]
  · intro F
    have h := signedSlope_integral_transport huv (show v<1 by linarith) F
    rw [show signedSlope u=1/2+a from signedSlope_tilt_inv (by linarith),
      show signedSlope v=1/2+2*a from signedSlope_tilt_inv (by linarith)] at h
    rw [h]
    field_simp [ne_of_gt ha,ne_of_gt hupos]

end Favard
