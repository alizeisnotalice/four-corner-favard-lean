import Favard.RefinedMomentLocalSpectrum
import Favard.RefinedEarlyCells
import Favard.RefinedCellSlope
import Favard.RelativeSpatialPartition

/-! The actual spectral cells supply the early physical-slope weighted tests. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

private theorem refinedSpectralAngularBudget_continuous (a : ℝ) (b : ℕ) :
    Continuous (refinedSpectralAngularBudget a b) := by
  let Q := refinedSpectralAngularInput a b
  have hQ := refinedSpectralAngularInput_integrable a b
  have hK := refinedAngularDecay_continuous b 4
  unfold refinedSpectralAngularBudget
  apply continuous_of_dominated (bound := fun w => (4:ℝ)^b*‖Q w‖)
  · intro z
    exact ((hK.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul hQ.aestronglyMeasurable)
  · intro z
    exact Filter.Eventually.of_forall fun w => by
      change ‖refinedAngularDecay b 4 (w-z)*Q w‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (refinedAngularDecay_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (refinedAngularDecay_le _ _ _) (norm_nonneg _)
  · exact hQ.norm.const_mul _
  · exact Filter.Eventually.of_forall fun w =>
      (hK.comp (continuous_const.sub continuous_id)).mul continuous_const

private theorem refinedSlope_apply_normalized {t : ℝ} (ht : 0 ≤ t) :
    refinedSlope (t/(1+t)) = t := by
  have h₁ : 0 < 1+t := by linarith
  have h₂ : 0 < 1-t/(1+t) := sub_pos.mpr ((div_lt_one h₁).mpr (by linarith))
  unfold refinedSlope
  field_simp [h₁.ne',h₂.ne']
  <;> ring

/-- The compact-slope early interpolation tests with all Fourier inputs
instantiated by the actual smoothing kernel. -/
theorem refinedChosen_early_square {a b : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b < 1)
    (hsp : refinedSpatialInverseInput a b) :
    ∃ C ≥ 0, ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2,
      refinedLocalEarlyTest (volume.restrict (Ioc a b))
        (refinedSmoothRate refinedChosenTest) i k ((k+2)/2) C := by
  let a₀ := a/(1+a)
  let b₀ := b/(1+b)
  let e := (a₀+1/3)/2
  have h₀ : 0 ≤ a := by linarith
  obtain ⟨ha₀,hab₀,hb₀⟩ := compact_slope_endpoints ha hab hb.le
  have hb₀' : b₀ < 1/2 := by dsimp [b₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have he : 1/3 < e := by dsimp [e,a₀]; linarith only [ha₀]
  have hea : e < a₀ := by dsimp [e,a₀]; linarith only [ha₀]
  have heb : e ≤ 1/2 := hea.le.trans (hab₀.le.trans hb₀)
  let d := refinedSmoothRate refinedChosenTest
  have hd (n : ℕ) : ContinuousOn (d n) (Icc a b) :=
    (refinedSmoothRate_continuousOn refinedChosenTest n).mono (fun t ht => by
      change -1 < t
      linarith only [ha,ht.1])
  let η := 3*a₀-1
  have hη : 0 < η := by dsimp [η,a₀]; linarith only [ha₀]
  obtain ⟨U,hU,hCU⟩ := refinedChosenRate_comparable hη
  have hc (t : ℝ) (ht : t ∈ Icc a b) (j : ℕ) : energyIncrement j t ≤ U*d j t ∧
      d j t ≤ U*energyIncrement j t := by
    have h := (compact_slope_image_mem h₀ ht).1
    have hu : 1+η ≤ normShift t := by
      change a/(1+a) ≤ t/(1+t) at h
      rw [normShift,mul_div_assoc]
      dsimp [η,a₀]
      linarith only [h]
    exact hCU (ha.le.trans ht.1) (ht.2.trans hb.le) hu j
  obtain ⟨A,hA,hEarly⟩ := refined_localEarly_of_cells ha hab hb.le hU hd hc hsp
  let V := A+1/(b-a)
  have hV : 0 ≤ V := by
    dsimp [V]
    exact add_nonneg (by linarith) (one_div_nonneg.mpr (sub_nonneg.mpr hab.le))
  obtain ⟨P,hP,hCell⟩ := refinedChosenCell_weighted he hea hab₀.le hb₀' (show 0≤4*V by positivity)
  obtain ⟨Q,hQ,hBudget⟩ := refinedSpectralAngularBudget_total (show 0≤e by linarith) heb
  let B := (b-a)+64*Q/refinedTau^2
  let S := max (4*P) B
  have hS : 0 ≤ S := (show 0≤4*P by positivity).trans (le_max_left _ _)
  obtain ⟨C,hC,hGo⟩ := hEarly V S hV hS
  refine ⟨C,hC,?_⟩
  intro k hk i hi
  let m := (k+2)/2
  let n := k-m
  have hnm : n ≤ m := by dsimp [n,m]; omega
  have hmn : m ≤ n+2 := by dsimp [n,m]; omega
  have hsplit : m+n = k := by dsimp [n,m]; omega
  have hK := kernelScale_pos m
  have hK₁ : kernelScale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA₀ : 0 < A := by linarith
  obtain ⟨N,L,x,hL,hLA,hVL,hx₀,hxN,hxm,hLx⟩ := relative_equal_bins hab hK hK₁ hA₀
  let z (t : ℝ) := t/(1+t)
  let E (v : ℝ) := refinedSpectralAngularBudget e n v
  let r (j : ℕ) := refinedCellSpectralBudget e n m (z (x j))
  let g (t : ℝ) := refinedTau^m+16*E (z t)
  have hR (j : ℕ) : 0 < r j := refinedCellSpectralBudget_pos _ _ _ _
  have hT (j : ℕ) (hj : j<N) : Icc (x j) (x (j+1)) ⊆ Icc a b :=
    Icc_subset_Icc (hx₀ ▸ hxm.monotone (Nat.zero_le j))
      (hxN ▸ hxm.monotone (Nat.succ_le_of_lt hj))
  have hxj (j : ℕ) (hj : j<N) : x j ∈ Icc a b :=
    hT j hj (left_mem_Icc.mpr (hxm.monotone (Nat.le_succ _)))
  have hxj' (j : ℕ) (hj : j<N) : x (j+1) ∈ Icc a b :=
    hT j hj (right_mem_Icc.mpr (hxm.monotone (Nat.le_succ _)))
  have hzj (j : ℕ) (hj : j<N) : z (x j) ∈ Icc a₀ b₀ :=
    compact_slope_image_mem h₀ (hxj j hj)
  have hzj' (j : ℕ) (hj : j<N) : z (x (j+1)) ∈ Icc a₀ b₀ :=
    compact_slope_image_mem h₀ (hxj' j hj)
  have hInt (j : ℕ) : x j ≤ x (j+1) := hxm.monotone (Nat.le_succ _)
  have hZint (j : ℕ) (hj : j<N) : z (x j) ≤ z (x (j+1)) :=
    (compact_slope_image_mem (h₀.trans (hxj j hj).1) (right_mem_Icc.mpr (hInt j))).1
  have hWidth (j : ℕ) (hj : j<N) : z (x (j+1))-z (x j) ≤ kernelScale m/A :=
    (refined_slope_width (ha.le.trans (hxj j hj).1) (hInt j) ((hxj' j hj).2.trans hb.le)).1.trans
      (by rw [hLx]; exact hLA)
  have hWidth' (j : ℕ) (hj : j<N) : kernelScale m ≤ V*(x (j+1)-x j) :=
    hLx j ▸ (div_le_iff₀ hL).mp hVL
  have hZwidth₁ (j : ℕ) (hj : j<N) : z (x (j+1))-z (x j) ≤ kernelScale m :=
    (hWidth j hj).trans (div_le_self hK.le (by linarith))
  have hZwidth₂ (j : ℕ) (hj : j<N) : kernelScale m ≤ (4*V)*(z (x (j+1))-z (x j)) :=
    (hWidth' j hj).trans ((mul_le_mul_of_nonneg_left
      (refined_slope_width (ha.le.trans (hxj j hj).1) (hInt j) ((hxj' j hj).2.trans hb.le)).2 hV).trans_eq (by ring))
  have hEC : Continuous E := refinedSpectralAngularBudget_continuous e n
  have hFullTest : refinedTest (volume.restrict (Ioc a₀ b₀)) E (Q*refinedTau^n) := by
    refine ⟨(hBudget n).1.integrableOn,?_⟩
    exact (setIntegral_le_integral (hBudget n).1 (Filter.Eventually.of_forall
      (refinedSpectralAngularBudget_nonneg e n))).trans (hBudget n).2
  have hSlope := refined_test_slope_of_angular ha.le hab.le hb.le hEC.continuousOn
    (fun v _ => refinedSpectralAngularBudget_nonneg e n v)
    (fun _ _ => rfl : ∀ t ∈ Icc a b, E (z t) = E (t/(1+t))) hFullTest
  have hGI : IntegrableOn g (Ioc a b) := (integrable_const _).add (hSlope.1.const_mul _)
  have hτ : 0 < refinedTau := by norm_num [refinedTau]
  have hτ₁ : refinedTau ≤ 1 := by norm_num [refinedTau]
  have hτn : refinedTau^n ≤ refinedTau^m/refinedTau^2 := by
    rw [le_div_iff₀ (pow_pos hτ _), ← pow_add]
    exact pow_le_pow_of_le_one hτ.le hτ₁ hmn
  have hG : (∫ t in Ioc a b, g t) ≤ B*refinedTau^m := by
    show (∫ t in Ioc a b, refinedTau^m+16*E (z t)) ≤ _
    rw [integral_add (integrable_const _) (hSlope.1.const_mul _),integral_const_mul,
      setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hab.le]
    have h := mul_le_mul_of_nonneg_left hSlope.2 (by norm_num : (0:ℝ)≤16)
    have h' := mul_le_mul_of_nonneg_left hτn (show 0≤64*Q by positivity)
    dsimp [B]
    calc
      _ ≤ (b-a)*refinedTau^m+64*Q*refinedTau^n := by linarith only [h,
        show 16*(4*(Q*refinedTau^n))=64*Q*refinedTau^n by ring]
      _ ≤ (b-a)*refinedTau^m+64*Q*(refinedTau^m/refinedTau^2) := add_le_add le_rfl h'
      _ = _ := by ring
  have hRs : (∑ j ∈ range N, (x (j+1)-x j)*r j) ≤ S*refinedTau^m := by
    have hcell (j : ℕ) (hj : j ∈ range N) :
        (x (j+1)-x j)*r j ≤ ∫ t in Ioc (x j) (x (j+1)), g t := by
      have hj' := mem_range.mp hj
      have hGIC : IntegrableOn g (Ioc (x j) (x (j+1))) :=
        hGI.mono_set (Ioc_subset_Ioc (hxj j hj').1 (hxj' j hj').2)
      have h := setIntegral_mono_on (integrableOn_const (C := r j) measure_Ioc_lt_top.ne) hGIC
        measurableSet_Ioc (fun t ht => by
          have htz := compact_slope_image_mem (h₀.trans (hxj j hj').1) (Ioc_subset_Icc_self ht)
          apply add_le_add le_rfl
          apply refinedSpectralAngularBudget_near
          rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤4^n by positivity),
            abs_of_nonneg (sub_nonneg.mpr htz.1)]
          calc
            _ ≤ (4:ℝ)^m*kernelScale m := mul_le_mul (pow_le_pow_right₀ (by norm_num) hnm)
              ((sub_le_sub_right htz.2 _).trans (hZwidth₁ j hj')) (sub_nonneg.mpr htz.1) (by positivity)
            _ = _ := by rw [kernelScale,← mul_pow]; norm_num)
      rw [setIntegral_const,Real.volume_real_Ioc_of_le (hInt j),smul_eq_mul] at h
      exact h
    refine (sum_le_sum hcell).trans ?_
    have hGIC : IntegrableOn g (Icc a b) := (integrableOn_Icc_iff_integrableOn_Ioc).mpr hGI
    have hsum := relative_sum_bins hx₀ hxN hxm.monotone hGIC
    simp_rw [integral_Icc_eq_integral_Ioc] at hsum
    rw [hsum]
    exact hG.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hτ.le _))
  let R := refinedCellParameter N x r
  have hActualBudget : refinedTest (volume.restrict (Ioc a b)) (fun t => R t/refinedTau^m) S := by
    simpa only [hx₀,hxN] using refinedCellParameter_budget hxm.monotone (pow_pos hτ _) hRs
  apply hGo hk hi hx₀ hxN hxm.monotone hWidth hWidth' R hActualBudget
  intro j hj
  let v (w : ℝ) := smoothX refinedAngularRate k m w^2/((refinedAngularRate m w)^(1/3:ℝ)*(r j)^(2/3:ℝ))
  let u (t : ℝ) := smoothX d k m t^2/(d m t^(1/3:ℝ)*(r j)^(2/3:ℝ))
  have hsub : Icc (z (x j)) (z (x (j+1))) ⊆ Icc a₀ (1/2) :=
    Icc_subset_Icc (hzj j hj).1 ((hzj' j hj).2.trans hb₀)
  have hAcont (p : ℕ) := (refinedAngularRate_continuousOn ha₀ p).mono hsub
  have hpos (w : ℝ) (hw : w ∈ Icc (z (x j)) (z (x (j+1)))) :
      0 < refinedAngularRate m w := refinedAngularRate_pos ha₀ (hsub hw).1 (hsub hw).2 m
  have hv : ContinuousOn v (Icc (z (x j)) (z (x (j+1)))) := by
    apply ((((hAcont (k+1)).sub (hAcont k)).abs.div (hAcont m)
      (fun w hw => (hpos w hw).ne')).pow 2).div
      (((hAcont m).rpow_const (fun _ _ => Or.inr (by norm_num))).mul continuousOn_const)
    intro w hw
    exact (mul_pos (Real.rpow_pos_of_pos (hpos w hw) _) (Real.rpow_pos_of_pos (hR j) _)).ne'
  have hv₀ (w : ℝ) (hw : w ∈ Icc (z (x j)) (z (x (j+1)))) : 0 ≤ v w :=
    div_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (hpos w hw).le _) (Real.rpow_nonneg (hR j).le _))
  have hEq (t : ℝ) (ht : t ∈ Icc (x j) (x (j+1))) : u t = v (z t) := by
    simp only [u,v,z,smoothX,d,refinedAngularRate,refinedSlope_apply_normalized (h₀.trans (hT j hj ht).1)]
  have hVj := hCell n m hnm hmn (hzj j hj).1 (hZint j hj) (hzj' j hj).2 (hZwidth₁ j hj) (hZwidth₂ j hj)
  rw [hsplit] at hVj
  have hTs := refined_test_slope_cell (ha.le.trans (hxj j hj).1) (hInt j)
      ((hxj' j hj).2.trans hb.le) hP hv hv₀ hEq hVj
  refine ⟨r j,hR j,(fun _ ht => refinedCellParameter_eq hxm.monotone hj ht), hTs.1,hTs.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (hInt _))

end Favard
