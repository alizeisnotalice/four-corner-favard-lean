import Favard.RefinedMomentWeightedSpatial
import Favard.RefinedMomentBins

/-! Actual equation (6) on an angular cell with both width bounds. -/
noncomputable section
open MeasureTheory Set
namespace Favard

theorem refinedSpectralAngularBudget_near (a : ℝ) (b : ℕ) {z z₀ : ℝ}
    (h : |(4:ℝ)^b*(z-z₀)| ≤ 1) :
    refinedSpectralAngularBudget a b z₀ ≤ 16*refinedSpectralAngularBudget a b z := by
  let R := refinedSpectralAngularInput a b
  have hRI : Integrable R := refinedSpectralAngularInput_integrable a b
  have hR₀ : ∀ w, 0 ≤ R w := refinedSpectralAngularInput_nonneg a b
  have hI (z' : ℝ) : Integrable (fun w => refinedAngularDecay b 4 (w-z')*R w) := by
    apply (hRI.const_mul ((4:ℝ)^b)).mono'
      (((refinedAngularDecay_continuous b 4).comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        hRI.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun w => by
      change ‖refinedAngularDecay b 4 (w-z')*R w‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (refinedAngularDecay_nonneg _ _ _) (hR₀ _))]
      exact mul_le_mul_of_nonneg_right (refinedAngularDecay_le _ _ _) (hR₀ _)
  unfold refinedSpectralAngularBudget
  rw [← integral_const_mul]
  apply integral_mono_ae (hI z₀) ((hI z).const_mul 16)
  exact Filter.Eventually.of_forall fun w => by
    have hh := refinedAngularDecay_near b 4 (w := w) h
    norm_num at hh
    exact (mul_le_mul_of_nonneg_right hh (hR₀ _)).trans_eq (by ring)

/-- The positive floor used to normalize the square and absorb exponential remainders. -/
def refinedCellSpectralBudget (a : ℝ) (b m : ℕ) (z₀ : ℝ) : ℝ :=
  refinedTau^m + refinedSpectralAngularBudget a b z₀

theorem refinedCellSpectralBudget_pos (a : ℝ) (b m : ℕ) (z₀ : ℝ) :
    0 < refinedCellSpectralBudget a b m z₀ :=
  add_pos_of_pos_of_nonneg (by positivity [refinedTau]) (refinedSpectralAngularBudget_nonneg _ _ _)

private theorem refinedCell_error_absorbed {a a' z₀ : ℝ} (ha : 1/3 < a) (haz : a ≤ z₀)
    (hz : z₀ ≤ 1/2) (b m : ℕ) :
    ((3*a-1)/2)^(1/3:ℝ)*(1/256:ℝ)^m ≤
      (triangleKernel m z₀)^(1/3:ℝ)*(refinedCellSpectralBudget a' b m z₀)^(2/3:ℝ) := by
  let F := (3*a-1)/2
  let q := (1/3:ℝ)^m
  let r := refinedTau^m
  have hF : 0 < F := by dsimp [F]; linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hτ : 0 < refinedTau := by norm_num [refinedTau]
  have hτ' : refinedTau ≤ 1 := by norm_num [refinedTau]
  have hr : 0 ≤ r := pow_nonneg hτ.le _
  have hr' : r ≤ 1 := pow_le_one₀ hτ.le hτ'
  have hLo := refinedTriangle_floor m ha haz hz
  change F*q ≤ triangleKernel m z₀ at hLo
  have hD := Real.rpow_le_rpow (mul_nonneg hF.le hq) hLo (by norm_num : (0:ℝ) ≤ 1/3)
  rw [Real.mul_rpow hF.le hq] at hD
  have hR : r ≤ refinedCellSpectralBudget a' b m z₀ :=
    le_add_of_nonneg_right (refinedSpectralAngularBudget_nonneg _ _ _)
  have hR' := Real.rpow_le_rpow hr hR (by norm_num : (0:ℝ) ≤ 2/3)
  have hPow : (1/256:ℝ)^m ≤ q*r := by
    dsimp only [q,r]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [refinedTau]) _
  calc
    _ ≤ F^(1/3:ℝ)*(q*r) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = (F^(1/3:ℝ)*q)*r := by ring
    _ ≤ (F^(1/3:ℝ)*q^(1/3:ℝ))*r^(2/3:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hq hq' (by norm_num))
        (Real.rpow_nonneg hF.le _)) (Real.self_le_rpow_of_le_one hr hr' (by norm_num))
        hr (by positivity)
    _ ≤ _ := mul_le_mul hD hR' (Real.rpow_nonneg hr _) (Real.rpow_nonneg ((mul_nonneg hF.le hq).trans hLo) _)

set_option maxHeartbeats 700000 in
/-- Eq. (6) for the actual smooth rate and canonical positive, convolution-based
cell budget. The quantity tested is normalized by the pointwise smoothed rate. -/
theorem refinedChosenCell_weighted {a' a c : ℝ} (ha' : 1/3 < a') (haa' : a' < a)
    (hac : a ≤ c) (hc : c < 1/2) {V : ℝ} (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b m : ℕ), b ≤ m → m ≤ b+2 → ∀ {l r : ℝ}, a ≤ l → l ≤ r → r ≤ c →
      r-l ≤ kernelScale m → kernelScale m ≤ V*(r-l) →
      refinedTest (volume.restrict (Ioc l r))
        (fun z => smoothX refinedAngularRate (m+b) m z^2/
          ((refinedAngularRate m z)^(1/3:ℝ)*(refinedCellSpectralBudget a' b m l)^(2/3:ℝ)))
        (C*(r-l)) := by
  have ha := ha'.trans haa'
  have ha'' : a ≤ 1/2 := hac.trans hc.le
  obtain ⟨P,hP,hPrefix⟩ := refinedChosenCell_square ha ha''
  obtain ⟨Q,hQ,hSpace⟩ := refinedChosenSpatial_weighted ha' haa' hac hc
  obtain ⟨A,hA,hNear⟩ := refinedTriangle_near ha ha''
  obtain ⟨U,hU,hRate⟩ := refinedAngularRate_comparable ha
  let F := ((3*a-1)/2)^(1/3:ℝ)
  let Z := (A*U)^(1/3:ℝ)
  let C := (P*(Q+(Q+1)/F))*V*Z
  have hF : 0 < F := Real.rpow_pos_of_pos (by linarith) _
  have hZ : 0 < Z := Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hU)) _
  have hC₀ : 0 ≤ P*(Q+(Q+1)/F) := by positivity [zero_le_one.trans hP,zero_le_one.trans hQ]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro b m hbm hmb l r hal hlr hrc hwidth hwidth'
  let D := triangleKernel m l
  let E := refinedSpectralAngularBudget a' b l
  let R := refinedCellSpectralBudget a' b m l
  let W := D^(1/3:ℝ)*R^(2/3:ℝ)
  let μ := volume.restrict (Ioc l r)
  let X := fun z => smoothX refinedAngularRate (m+b) m z^2
  have hR := refinedCellSpectralBudget_pos a' b m l
  have hD : 0 < D := (mul_pos (show 0 < (3*a-1)/2 by linarith) (by positivity)).trans_le
    (refinedTriangle_floor m ha hal (hlr.trans (hrc.trans hc.le)))
  have hW : 0 < W := mul_pos (Real.rpow_pos_of_pos hD _) (Real.rpow_pos_of_pos hR _)
  have hdist (z : ℝ) (hz : z ∈ Ioc l r) : |z-l| ≤ kernelScale m := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
    exact (sub_le_sub_right hz.2 l).trans hwidth
  have hshort (z : ℝ) (hz : z ∈ Ioc l r) : |(4:ℝ)^b*(z-l)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^b)]
    have hh := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hbm)
      (hdist z hz) (abs_nonneg _) (show 0 ≤ (4:ℝ)^m by positivity)
    exact hh.trans_eq (by rw [kernelScale,← mul_pow]; norm_num)
  obtain ⟨G,hG,hG₀,hGenv,hGint⟩ := hSpace b m hbm hmb (show l ∈ Icc a c from ⟨hal,hlr.trans hrc⟩)
  have hS := hPrefix m b hbm hmb hal hlr (hrc.trans hc.le) hal (hlr.trans (hrc.trans hc.le))
    hdist hG hG₀ (fun z hz => hGenv z (hshort z hz))
  have hFloor : (1/256:ℝ)^m ≤ W/F := by
    apply (le_div_iff₀ hF).mpr
    rw [mul_comm]
    exact refinedCell_error_absorbed (a' := a') ha hal (hlr.trans (hrc.trans hc.le)) b m
  have hEb : D^(1/3:ℝ)*E^(2/3:ℝ) ≤ W := by
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hD.le _)
    exact Real.rpow_le_rpow (refinedSpectralAngularBudget_nonneg _ _ _)
      (le_add_of_nonneg_left (by positivity [refinedTau])) (by norm_num)
  have hGint' : (∫ x, G x) ≤ Q*(W+W/F) :=
    hGint.trans (mul_le_mul_of_nonneg_left (add_le_add hEb hFloor) (zero_le_one.trans hQ))
  have hL : 0 ≤ r-l := sub_nonneg.mpr hlr
  have hK : 0 ≤ kernelScale m := (kernelScale_pos _).le
  have hTest : (∫ z, X z ∂μ) ≤ (W/Z)*(C*(r-l)) := by
    calc
      _ ≤ P*(kernelScale m*(∫ x, G x)+(r-l)*(1/256:ℝ)^m) := hS.2
      _ ≤ P*(kernelScale m*(Q*(W+W/F))+kernelScale m*(W/F)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hGint' hK)
          (mul_le_mul hwidth hFloor (by positivity) hK)) (zero_le_one.trans hP)
      _ = (P*(Q+(Q+1)/F))*kernelScale m*W := by ring
      _ ≤ (P*(Q+(Q+1)/F))*(V*(r-l))*W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth' hC₀) hW.le
      _ = _ := by dsimp [C]; field_simp [hZ.ne']
  have hZL (z : ℝ) (hz : z ∈ Ioc l r) :
      W/Z ≤ (refinedAngularRate m z)^(1/3:ℝ)*R^(2/3:ℝ) := by
    have hzl : a ≤ z := hal.trans hz.1.le
    have hzr : z ≤ 1/2 := hz.2.trans (hrc.trans hc.le)
    have hT : D ≤ A*triangleKernel m z := hNear m hzl hzr (by
      simpa only [abs_sub_comm] using hdist z hz)
    have hT' : D ≤ (A*U)*refinedAngularRate m z :=
      hT.trans ((mul_le_mul_of_nonneg_left (hRate m hzl hzr).1 (zero_le_one.trans hA)).trans_eq (by ring))
    have hp := Real.rpow_le_rpow hD.le hT' (by norm_num : (0:ℝ) ≤ 1/3)
    rw [Real.mul_rpow (by positivity) (refinedAngularRate_pos ha hzl hzr m).le] at hp
    apply (div_le_iff₀ hZ).mpr
    exact (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hR.le _)).trans_eq (by dsimp [W,Z]; ring)
  have hCont : ContinuousOn (fun z => (refinedAngularRate m z)^(1/3:ℝ)*R^(2/3:ℝ)) (Ioc l r) :=
    ((((refinedAngularRate_continuousOn ha m).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hal (hrc.trans hc.le)))).rpow_const
        (fun _ _ => Or.inr (by norm_num))).mul continuousOn_const)
  exact refined_bin_normalize (div_pos hW hZ) hS.1 (hCont.aemeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun z hz => ⟨sq_nonneg _,hZL z hz⟩)) hTest

end Favard
