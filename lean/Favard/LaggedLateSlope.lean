import Favard.LaggedSquareSlope
import Favard.LaggedSquareRegularity
import Favard.LaggedSquareBad
import Favard.LaggedRunInduction

/-! The spatial increment energies control the increments of the actual
lagged rates in the original slope coordinate. -/

noncomputable section
open Set MeasureTheory Finset
namespace Favard

abbrev laggedSlopeMeasure : Measure ℝ :=
  volume.restrict (Ioc laggedFirstGapLeft laggedFirstGapRight)

def laggedSlopeIncrement (P Q : List ℝ) (h : ℝ) (b : ℕ) (t : ℝ) : ℝ :=
  laggedMixedIncrement Q h b (laggedAngle t) / laggedRunD P t

theorem laggedSlopeIncrement_measurable (P Q : List ℝ) (h : ℝ) (b : ℕ) :
    Measurable (laggedSlopeIncrement P Q h b) := by
  have htest (P : List ℝ) : Continuous (fun z => laggedMixedTest (3*z) P tent) := by
    simp only [← laggedInitialMass_transfer, laggedInitialMass]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      (laggedMixedTent_joint_continuous P).comp (show Continuous
        (fun z : ℝ => (z, (5+laggedDigit j)*(3*z)-3)) by fun_prop))
  have hφ : Measurable laggedAngle := by
    unfold laggedAngle
    fun_prop
  have hD : Measurable (laggedRunD P) := by
    change Measurable (fun t => laggedMixedTest (laggedU t) P tent)
    simpa only [laggedU_eq_angle, Function.comp_def] using (htest P).measurable.comp hφ
  exact (((htest (Q++List.replicate (b+1) h)).sub
    (htest (Q++List.replicate b h))).measurable.comp hφ).div hD

theorem laggedSlopeIncrement_eq (P : List ℝ) (h : ℝ) (b r : ℕ) (t : ℝ) :
    laggedSlopeIncrement P (P++List.replicate r h) h b t =
      laggedRunR P h (r+b+1) t-laggedRunR P h (r+b) t := by
  unfold laggedSlopeIncrement laggedMixedIncrement laggedRunR laggedRunD
  rw [← laggedU_eq_angle, sub_div]
  simp only [List.append_assoc, ← List.replicate_add, Nat.add_assoc]

theorem laggedSlopeIncrement_eq_short (P : List ℝ) (h : ℝ) (b : ℕ) (t : ℝ) :
    laggedSlopeIncrement P P h b t =
      laggedRunR P h (b+1) t-laggedRunR P h b t := by
  simpa only [List.replicate_zero, List.append_nil, zero_add] using
    laggedSlopeIncrement_eq P h b 0 t

abbrev laggedSlopeAngleLo : ℝ := laggedAngle laggedFirstGapRight
abbrev laggedSlopeAngleHi : ℝ := laggedAngle laggedFirstGapLeft

private theorem laggedSlopeAngle_bounds :
    0 < laggedSlopeAngleLo ∧ laggedSlopeAngleLo < laggedSlopeAngleHi ∧ laggedSlopeAngleHi < 1 := by
  norm_num [laggedAngle]

theorem laggedSlopeAngle_walls {z : ℝ} (hz : z ∈ Icc laggedSlopeAngleLo laggedSlopeAngleHi) :
    3*z ∈ Icc (13821/18432:ℝ) (13827/18432) := by
  have hlo : (13821/18432:ℝ) ≤ 3*laggedSlopeAngleLo := by norm_num [laggedAngle]
  have hhi : 3*laggedSlopeAngleHi ≤ (13827/18432:ℝ) := by norm_num [laggedAngle]
  exact ⟨hlo.trans (mul_le_mul_of_nonneg_left hz.1 (by norm_num)),
    (mul_le_mul_of_nonneg_left hz.2 (by norm_num)).trans hhi⟩

private theorem laggedSlopeTest_continuous (P : List ℝ) :
    Continuous (fun z => laggedMixedTest (3*z) P tent) := by
  simp only [← laggedInitialMass_transfer, laggedInitialMass]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
    (laggedMixedTent_joint_continuous P).comp (show Continuous
      (fun z : ℝ => (z, (5+laggedDigit j)*(3*z)-3)) by fun_prop))

theorem laggedSlopeTest_pos (P : List ℝ) {z : ℝ}
    (hz : z ∈ Icc laggedSlopeAngleLo laggedSlopeAngleHi) :
    0 < laggedMixedTest (3*z) P tent := by
  obtain ⟨ht,he⟩ := laggedAngle_inverse_mem
    (show 0 ≤ laggedFirstGapLeft by norm_num)
    (show laggedFirstGapLeft ≤ laggedFirstGapRight by norm_num) hz
  simpa only [laggedRunD, laggedU_eq_angle, he] using laggedRunD_pos P ht

theorem laggedSlope_square (P Q : List ℝ) (h : ℝ) (b : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ {x y : ℝ}, Icc x y ⊆ Icc laggedSlopeAngleLo laggedSlopeAngleHi →
      y-x ≤ kernelScale Q.length/2048 →
      ∀ z ∈ Icc x y, laggedActiveMass (Icc x y) Q ≤ K*laggedMixedTest (3*z) P tent) :
    Integrable (fun t => laggedSlopeIncrement P Q h b t ^ 2) laggedSlopeMeasure ∧
    (∫ t, laggedSlopeIncrement P Q h b t ^ 2 ∂laggedSlopeMeasure) ≤
      (25/4)*(K^2*(2048+1/(laggedSlopeAngleHi-laggedSlopeAngleLo))/5) *
        ((∫ z in Icc laggedSlopeAngleLo laggedSlopeAngleHi, ∫ u, laggedSpaceEnergy false h b u z) +
        (kernelScale Q.length)^2*(∫ z in Icc laggedSlopeAngleLo laggedSlopeAngleHi, ∫ u,
          laggedSpaceEnergy true h b u z)) := by
  let I := Icc laggedSlopeAngleLo laggedSlopeAngleHi
  let F (z : ℝ) := (laggedMixedIncrement Q h b z / laggedMixedTest (3*z) P tent)^2
  let a := laggedFirstGapLeft
  let d := laggedFirstGapRight
  have ha : 0 ≤ a := by norm_num
  have had : a ≤ d := by norm_num
  have hd : d ≤ 1 := by norm_num
  have hI : I ⊆ Icc 0 1 := Icc_subset_Icc laggedSlopeAngle_bounds.1.le laggedSlopeAngle_bounds.2.2.le
  have hD (z) (hz : z ∈ I) := laggedSlopeTest_pos P hz
  have hC : ContinuousOn F I :=
    ((((laggedSlopeTest_continuous _).sub (laggedSlopeTest_continuous _)).continuousOn.div
      (laggedSlopeTest_continuous _).continuousOn (fun z hz => (hD z hz).ne')).pow 2)
  have hpos (t : ℝ) (ht : t ∈ Icc a d) : (0:ℝ) < 1+4*t := by
    linarith only [ha,ht.1]
  have hφ : ContinuousOn laggedAngle (Icc a d) :=
    continuousOn_const.div
      ((continuous_const.add (continuous_const.mul continuous_id) :
        Continuous (fun t : ℝ => 1+4*t)).continuousOn)
      (fun t ht => (hpos t ht).ne')
  have he : (fun t => laggedSlopeIncrement P Q h b t ^ 2) = (fun t => F (laggedAngle t)) := by
    funext t
    simp only [laggedSlopeIncrement, F, laggedRunD, laggedU_eq_angle]
  rw [he]
  constructor
  · apply ((hC.comp hφ (fun _ ht => laggedAngle_image_mem ha ht)).integrableOn_compact isCompact_Icc).mono_set
    exact Ioc_subset_Icc_self
  · have hz : ∀ z ∈ I, 0 ≤ F z := fun z _ => sq_nonneg _
    have hswap := laggedAngle_integral_compare ha had hd hC hz
    obtain ⟨L,hL⟩ := laggedSuffix_param_lip h b
    have hspace e := integrable_laggedSpaceEnergy e h b laggedSlopeAngle_bounds.1
      laggedSlopeAngle_bounds.2.2
    have hSquare := lagged_square_over_bins Q h b laggedSlopeAngle_bounds.2.1 hI hK hD hcount
      (fun u => ⟨L,hL u⟩) hspace (hC.integrableOn_compact isCompact_Icc)
    rw [← integral_Icc_eq_integral_Ioc]
    exact hswap.trans ((mul_le_mul_of_nonneg_left hSquare (by norm_num : (0:ℝ) ≤ 25/4)).trans_eq (by ring))

end Favard
