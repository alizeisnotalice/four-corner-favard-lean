import Favard.AngularDensity
import Favard.TentBound
import Favard.Tiles

/-! The L¹ rate comparison needed for the delayed variance on a shrinking shell. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

private theorem blockVariance_exp_sub_one {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp x-1 ≤ x*Real.exp 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hh : Real.exp x-1 ≤ x*Real.exp x := by linarith only [h]
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx₁) hx)

private theorem blockVarianceRate_point (m : ℕ) {a t : ℝ} (ha : 0<a) (ha₁ : a≤1/48)
    (hm : 48*a*m≤1) (ht : t ∈ Icc (1/2+a) (1/2+2*a)) :
    |energyIncrement m t-tilt t| ≤ 96*a^2*(m:ℝ)*Real.exp 1 := by
  let p := tilt t
  have ht₀ : 1/2 ≤ t := by linarith [ht.1]
  have ht₁ : t ≤ 1 := by linarith [ht.2]
  have hd : 0 < 1+t := by linarith
  have hp : 0≤p := div_nonneg (sub_nonneg.mpr ht₀) hd.le
  have hp₂ : p ≤ 2*a := by
    refine (div_le_iff₀ hd).2 ?_
    nlinarith only [ht.2,mul_nonneg ha.le (show 0≤t by linarith)]
  obtain ⟨hl,hu⟩ := energyIncrement_tent_bounds m ht₀ ht₁ (show p≤1/24 by linarith)
  change p*(1-24*p)^m ≤ energyIncrement m t at hl
  change energyIncrement m t ≤ p*(1+24*p)^m at hu
  let x := 24*p*(m:ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 48*a*m := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hp₂]) (Nat.cast_nonneg m)
  have hx₁ := hx'.trans hm
  have hlo : 1-x ≤ (1-24*p)^m := by
    have h := one_add_mul_le_pow (a := -24*p) (by linarith : -2 ≤ -24*p) m
    simpa only [x,sub_eq_add_neg,neg_mul,mul_neg,mul_comm (m:ℝ)] using h
  have hup : (1+24*p)^m ≤ Real.exp x := by
    dsimp [x]
    rw [mul_comm (24*p),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (24*p)]) m
  have h₁ := (mul_le_mul_of_nonneg_left hlo hp).trans hl
  have h₂ := hu.trans (mul_le_mul_of_nonneg_left hup hp)
  have hxexp := le_mul_of_one_le_right hx (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))
  have hA : p-energyIncrement m t ≤ p*(x*Real.exp 1) := by
    have h := mul_le_mul_of_nonneg_left hxexp hp
    linarith only [h₁,h]
  have hB : energyIncrement m t-p ≤ p*(x*Real.exp 1) := by
    have h := mul_le_mul_of_nonneg_left (blockVariance_exp_sub_one hx hx₁) hp
    linarith only [h₂,h]
  have h : |energyIncrement m t-p| ≤ p*(x*Real.exp 1) := abs_le.mpr ⟨by linarith only [hA],hB⟩
  refine h.trans ?_
  calc
    _ ≤ (2*a)*((48*a*m)*Real.exp 1) :=
      mul_le_mul hp₂ (mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le)
        (mul_nonneg hx (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

/-- Finite-depth approximation of the integrated absolute rate defect.
A depth of order `log(1/a)` gives the `a³ log(1/a)` unnormalized shell bound. -/
theorem blockVarianceRate_shell (m : ℕ) {a : ℝ} (ha : 0<a) (ha₁ : a≤1/48)
    (hm : 48*a*m≤1) :
    (∫ t in (1/2+a)..(1/2+2*a), |limitingRate t-tilt t|) ≤
      96*a^3*(m:ℝ)*Real.exp 1 + (4*variationConstant)/(1-densityRatio)*densityRatio^m := by
  let s := Ioc (1/2+a) (1/2+2*a)
  let J := Ioc (1/2:ℝ) 1
  have hs : s ⊆ J := Ioc_subset_Ioc (by linarith) (by linarith)
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  have htilt : ContinuousOn tilt (Icc (1/2:ℝ) 1) :=
    (continuousOn_id.sub continuousOn_const).div (continuousOn_const.add continuousOn_id)
      (fun t ht => show 1+t ≠ 0 by linarith [ht.1])
  have hI : IntegrableOn (energyIncrement m) J :=
    ((continuousOn_energyIncrement m).intervalIntegrable_of_Icc (μ := volume) (by norm_num)).1
  have hT : IntegrableOn tilt J := (htilt.intervalIntegrable_of_Icc (μ := volume) (by norm_num)).1
  have h₁ : IntegrableOn (fun t => |energyIncrement m t-limitingRate t|) J :=
    (hI.sub angular_density_convergence.1).abs
  have h₂ : IntegrableOn (fun t => |energyIncrement m t-tilt t|) s :=
    ((hI.mono_set hs).sub (hT.mono_set hs)).abs
  let B := 96*a^2*(m:ℝ)*Real.exp 1
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ t in s, |energyIncrement m t-limitingRate t|+|energyIncrement m t-tilt t| := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((h₁.mono_set hs).add h₂)
        (ae_of_all _ fun t => ?_)
      change |limitingRate t-tilt t| ≤ |energyIncrement m t-limitingRate t|+|energyIncrement m t-tilt t|
      rw [show limitingRate t-tilt t = (energyIncrement m t-tilt t)-(energyIncrement m t-limitingRate t) by ring]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    _ = (∫ t in s, |energyIncrement m t-limitingRate t|) + ∫ t in s, |energyIncrement m t-tilt t| :=
      integral_add (h₁.mono_set hs) h₂
    _ ≤ ((4*variationConstant)/(1-densityRatio)*densityRatio^m) + a*B := by
      refine add_le_add ?_ ?_
      · refine (integral_mono_measure (Measure.restrict_mono hs le_rfl) (ae_of_all _ fun _ => abs_nonneg _) h₁).trans ?_
        exact angular_density_convergence.2.2 m
      · calc
          _ ≤ ∫ _ in s, B := by
            refine integral_mono_ae h₂ (integrableOn_const measure_Ioc_lt_top.ne) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet s)] with t ht
            exact blockVarianceRate_point m ha ha₁ hm (Ioc_subset_Icc_self ht)
          _ = _ := by
            have hv := Real.volume_real_Ioc (a := 1/2+a) (b := 1/2+2*a)
            rw [setIntegral_const,smul_eq_mul]
            change volume.real (Ioc (1/2+a) (1/2+2*a))*B = _
            rw [hv, max_eq_left (by linarith : 0≤(1/2+2*a)-(1/2+a))]
            ring
    _ = _ := by dsimp [B]; ring

end Favard
