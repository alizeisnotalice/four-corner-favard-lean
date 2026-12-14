import Favard.RefinedMomentLocalSpectrum
import Favard.RefinedCellSlope

/-! The actual smoothed late square at the same 5/2 spectral input as the
weighted early estimate. -/
noncomputable section
open MeasureTheory Set
namespace Favard

/-- Whole-slope late square from the actual angular spectrum, with decay base
`refinedTau^(2/3)`. -/
theorem refinedChosen_late_square {a b : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b<1) :
    ∃ C ≥ 0, ∀ k : ℕ, 1≤k → refinedTest (volume.restrict (Ioc a b))
      (fun t => smoothX (refinedSmoothRate refinedChosenTest) k ((k+2)/2) t^2/
        (refinedTau^(2/3:ℝ))^((k+2)/2)) C := by
  let a₀ := a/(1+a)
  let b₀ := b/(1+b)
  let e := (a₀+1/3)/2
  obtain ⟨ha₀,hab₀,hb₀⟩ := compact_slope_endpoints ha hab hb.le
  have hb₀' : b₀ < 1/2 := by
    dsimp [b₀]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have he : 1/3 < e := by dsimp only [e]; change 1/3 < (a/(1+a)+1/3)/2; linarith only [ha₀]
  have hea : e<a₀ := by dsimp [e,a₀]; linarith only [ha₀]
  have heb : e≤1/2 := hea.le.trans (hab₀.le.trans hb₀)
  obtain ⟨U,hU,hComp⟩ := refinedAngularRate_comparable ha₀
  obtain ⟨H,hH,hOsc⟩ := refinedTriangle_near ha₀ (hab₀.le.trans hb₀)
  have hU₀ := zero_le_one.trans hU
  have hH₀ := zero_le_one.trans hH
  have hCont (n : ℕ) : ContinuousOn (refinedAngularRate n) (Icc a₀ b₀) :=
    (refinedAngularRate_continuousOn ha₀ n).mono (Icc_subset_Icc_right hb₀)
  have hPos (z : ℝ) (hz : z ∈ Icc a₀ b₀) (n : ℕ) : 0 < refinedAngularRate n z :=
    refinedAngularRate_pos ha₀ hz.1 (hz.2.trans hb₀) n
  have hO (n : ℕ) (z : ℝ) (hz : z ∈ Icc a₀ b₀) (y : ℝ) (hy : y ∈ Icc a₀ b₀)
      (hgap : |z-y|≤kernelScale n) : refinedAngularRate n z ≤ (U^2*H)*refinedAngularRate n y := by
    calc
      _ ≤ U*triangleKernel n z := (hComp n hz.1 (hz.2.trans hb₀)).2
      _ ≤ U*(H*triangleKernel n y) := mul_le_mul_of_nonneg_left (hOsc n hy.1 (hy.2.trans hb₀) hgap) hU₀
      _ ≤ U*(H*(U*refinedAngularRate n y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hComp n hy.1 (hy.2.trans hb₀)).1 hH₀) hU₀
      _ = _ := by ring
  have hMass (n : ℕ) : (∫ z in Ioc a₀ b₀, refinedAngularRate n z) ≤ U/16 := by
    have hI := ((hCont n).intervalIntegrable_of_Icc (μ := volume) hab₀.le).1
    have hT := (((continuous_triangleKernel n).continuousOn.const_mul U).intervalIntegrable_of_Icc
      (μ := volume) hab₀.le).1
    have h := setIntegral_mono_on hI hT measurableSet_Ioc (fun z hz =>
      (hComp n (hz.1.le) (hz.2.trans hb₀)).2)
    rw [integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (refined_triangleKernel_mass n a₀ b₀) hU₀).trans_eq (by ring))
  obtain ⟨Q,hQ,hQb⟩ := refinedSpectralAngularBudget_total (show 0≤e by linarith) heb
  obtain ⟨C,hC,hCz⟩ := refined_late_square_in_angle hab₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU) hH) (show 0≤U/16 by positivity) hQ hCont hPos hO hMass
    (refinedSpectralAngularBudget e) (refinedSpectralAngularBudget_nonneg e) hQb
    (fun n _ _ h => refinedSpectralAngularBudget_near e n h)
    (fun V hV => refinedChosenCell_weighted he hea hab₀.le hb₀' hV)
  refine ⟨4*C,by positivity,?_⟩
  intro k hk
  let m := (k+2)/2
  let g (z : ℝ) := smoothX refinedAngularRate k m z^2
  let u (t : ℝ) := smoothX (refinedSmoothRate refinedChosenTest) k m t^2
  let S := (refinedTau^(2/3:ℝ))^m
  have hS : 0 < S := by dsimp [S]; positivity [refinedTau]
  have hg : ContinuousOn g (Icc a₀ b₀) :=
    (((((hCont (k+1)).sub (hCont k)).abs).div (hCont m) (fun z hz => (hPos z hz m).ne')).pow 2)
  have heq (t : ℝ) (ht : t∈Icc a b) : u t = g (t/(1+t)) := by
    have h₁ : 0 < 1+t := by linarith only [ht.1,ha]
    have h₂ : 0 < 1-t/(1+t) := sub_pos.mpr ((div_lt_one h₁).mpr (by linarith))
    have hInv : refinedSlope (t/(1+t)) = t := by
      unfold refinedSlope
      field_simp [h₁.ne',h₂.ne']
      ring
    simp only [u,g,smoothX,refinedAngularRate,hInv]
  obtain ⟨hI,hV⟩ := refined_test_slope_of_angular ha.le hab.le hb.le hg
    (fun _ _ => sq_nonneg _) heq (hCz k hk)
  refine ⟨hI.div_const S,?_⟩
  change (∫ t in Ioc a b, u t/S) ≤ _
  rw [integral_div,div_le_iff₀ hS]
  exact hV.trans_eq (by ring)

end Favard
#print axioms Favard.refinedChosen_late_square
