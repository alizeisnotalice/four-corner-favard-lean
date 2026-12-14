import Favard.LaggedGeometry
import Favard.InverseSlopeMap

/-! The delayed angular coordinate is decreasing. Its inverse
has a uniformly bounded Jacobian on the basic slope band. -/
noncomputable section
open MeasureTheory Set
namespace Favard

def laggedAngle (t : ℝ) : ℝ := 1/(1+4*t)

theorem laggedU_eq_angle (t : ℝ) : laggedU t = 3*laggedAngle t := by
  unfold laggedU laggedAngle
  ring

theorem laggedAngle_image_mem {a b t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a b) :
    laggedAngle t ∈ Icc (laggedAngle b) (laggedAngle a) := by
  unfold laggedAngle
  have hA : 0 < 1+4*a := by linarith
  have hT : 0 < 1+4*t := by linarith only [ha,ht.1]
  have hB : 0 < 1+4*b := by linarith only [ha,ht.1,ht.2]
  exact ⟨one_div_le_one_div_of_le hT (by linarith only [ht.2]),
    one_div_le_one_div_of_le hA (by linarith only [ht.1])⟩

theorem laggedAngle_inverse_mem {a b z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : z ∈ Icc (laggedAngle b) (laggedAngle a)) :
    let t := (1/z-1)/4
    t ∈ Icc a b ∧ laggedAngle t = z := by
  have hA : 0 < 1+4*a := by linarith
  have hB : 0 < 1+4*b := by linarith only [ha,hab]
  have hz₀ : 0 < z := (one_div_pos.mpr hB).trans_le hz.1
  have hi (x : ℝ) (hx : 0 < x) : (1:ℝ)/(1/x) = x := by simp [one_div]
  have hlo := one_div_le_one_div_of_le hz₀ hz.2
  have hup := one_div_le_one_div_of_le (one_div_pos.mpr hB) hz.1
  change 1/(1/(1+4*a)) ≤ 1/z at hlo
  change 1/z ≤ 1/(1/(1+4*b)) at hup
  rw [hi _ hA] at hlo
  rw [hi _ hB] at hup
  refine ⟨⟨by linarith only [hlo],by linarith only [hup]⟩,?_⟩
  unfold laggedAngle
  rw [show 1+4*((1/z-1)/4) = 1/z by ring,hi _ hz₀]

set_option maxHeartbeats 900000 in
theorem laggedAngle_integral_compare {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (laggedAngle b) (laggedAngle a)))
    (h₀ : ∀ z ∈ Icc (laggedAngle b) (laggedAngle a), 0 ≤ g z) :
    (∫ t in Icc a b, g (laggedAngle t)) ≤
      (25/4)*(∫ z in Icc (laggedAngle b) (laggedAngle a), g z) := by
  let j (t : ℝ) := 4/(1+4*t)^2
  have ht (t : ℝ) (hx : t ∈ Icc a b) : 0 < 1+4*t := by linarith only [hx.1,ha]
  have hba : laggedAngle b ≤ laggedAngle a :=
    (laggedAngle_image_mem ha (right_mem_Icc.2 hab)).2
  have hden : Continuous (fun t : ℝ => 1+4*t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hc : ContinuousOn laggedAngle (Icc a b) := continuousOn_const.div
    hden.continuousOn (fun t hx => (ht t hx).ne')
  have hd : ContinuousOn j (Icc a b) := continuousOn_const.div
    (hden.pow 2).continuousOn (fun t hx => pow_ne_zero 2 (ht t hx).ne')
  have hgf := hg.comp hc (fun _ hx => laggedAngle_image_mem ha hx)
  have hEq : (∫ t in Icc a b, g (laggedAngle t)*j t) =
      ∫ z in Icc (laggedAngle b) (laggedAngle a), g z := by
    have hderiv (t : ℝ) (hx : t ∈ uIcc a b) : HasDerivAt laggedAngle (-j t) t := by
      have hx' : t ∈ Icc a b := uIcc_of_le hab ▸ hx
      have hl := ((hasDerivAt_id t).const_mul 4).const_add 1
      have hh := (hasDerivAt_const t (1:ℝ)).div hl (ht t hx').ne'
      convert hh using 1
      · rfl
      · dsimp [j]
        ring
    have hgc : ContinuousOn g (laggedAngle '' uIcc a b) := hg.mono (by
      rintro z ⟨t,hz,rfl⟩
      exact laggedAngle_image_mem ha (uIcc_of_le hab ▸ hz))
    have hjcont : ContinuousOn (fun t => -j t) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hd.neg
    have h := intervalIntegral.integral_comp_mul_deriv' hderiv hjcont hgc
    change (∫ t in a..b, g (laggedAngle t)*(-j t)) = _ at h
    rw [show (fun t => g (laggedAngle t)*(-j t)) =
      fun t => -(g (laggedAngle t)*j t) by funext t; ring,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_symm (a:=laggedAngle b) (b:=laggedAngle a)] at h
    have hh := neg_inj.mp h
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hba,
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at hh
    exact hh
  rw [← hEq,← integral_const_mul]
  apply setIntegral_mono_on (hgf.integrableOn_compact isCompact_Icc)
    (((hgf.mul hd).integrableOn_compact isCompact_Icc).const_mul _) measurableSet_Icc
  intro t hT
  have ht' : 1+4*t ≤ 5 := by linarith only [hT.2,hb]
  have hs : (1+4*t)^2 ≤ 25 := by
    exact (pow_le_pow_left₀ (ht t hT).le ht' 2).trans_eq (by norm_num)
  have hj : 1 ≤ (25/4:ℝ)*j t := by
    unfold j
    rw [show (25/4:ℝ)*(4/(1+4*t)^2) = 25/(1+4*t)^2 by ring]
    exact (le_div_iff₀ (pow_pos (ht t hT) 2)).2 (by simpa only [one_mul] using hs)
  change g (laggedAngle t) ≤ (25/4)*(g (laggedAngle t)*j t)
  exact (le_mul_of_one_le_right (h₀ _ (laggedAngle_image_mem ha hT)) hj).trans_eq (by ring)

end Favard
