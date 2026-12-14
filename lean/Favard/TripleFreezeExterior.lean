import Favard.TripleFreezeRecurrence
import Favard.CubicChartFourierTail
import Favard.CubicBump
import Favard.ExteriorChartsFourier

/-! On each compact Fourier mass level, the actual frozen conditional law satisfies
the contrast bound needed by the stopped smoothing recurrence. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal FourierTransform
namespace Favard.TripleFreeze
open TripleGeometry

theorem frozenLinContrast_le {φ : ℝ → ℝ} (hc : Continuous φ)
    (hi : Integrable (fun x => (φ x : ℂ))) (hF : Integrable (𝓕 (fun x => (φ x : ℂ))))
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, ‖𝓕 (fun t => (φ t : ℂ)) x-𝓕 (fun t => (φ t : ℂ)) y‖ ≤ L*|x-y|)
    (hbound : ∀ x, ‖𝓕 (fun t => (φ t : ℂ)) x‖ ≤ B)
    (k j s : ℕ) (u : Snapshot j (reveal s) (reveal s))
    (ha : u ∈ closeRecord (exteriorFourierLevel k) 3 j s) :
    frozenLinContrast (exteriorFourierLevel k) 3 φ j s u ≤
      (4*(L+2*B)*k) * (cubicFreezeFrequency s)^(-(1/16):ℝ)/cubicFreezeMesh s := by
  let m := reveal s
  let d := cubicFreezeMesh s
  let T := cubicFreezeFrequency s
  let z := goodAngle (exteriorFourierLevel k) 3 j s u
  let r := readR j m u
  let α := kernelScale (j+1)*r
  let μ := linearTailLaw z α r
  let F : ℝ → ℂ := 𝓕 (fun x => (φ x : ℂ))
  have hd : 0 < d := by unfold d cubicFreezeMesh; positivity
  have hT : 0 < T := by unfold T cubicFreezeFrequency; positivity
  have hz : z ∈ exteriorFourierLevel k := by
    have ha' : merge j m m u (fun _ => 0) ∈ Active (exteriorFourierLevel k) 3 j s :=
      (active_merge ..).mpr ha
    have hz' := (goodAngle_spec ha').1
    rw [snapshot_merge] at hz'
    exact hz'
  have hFcont : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  obtain ⟨h₁,h₂⟩ := readR_bounds j m u
  have hcoeff := (cubicGoodSet_integral_contrast_le (show (k:ℝ≥0∞) < ∞ by finiteness)
    hz.2 (c₁ := 1) (c₂ := α-1) (c₃ := -r) (by norm_num) h₁.1 h₂.1
    hFcont hL hB hLip hbound hT).2
  have hnorm (x : ℝ) : ‖lawFourier μ x‖ =
      ‖projectionLawFourierZ z x * projectionLawFourierZ z ((α-1)*x) *
        projectionLawFourierZ z (-r*x)‖ :=
    norm_lawFourier_linearTailLaw (by linarith [hz.1.1]) (by linarith [hz.1.2]) α r x
  rw [frozenLinContrast_eq_integral _ _ hc.measurable]
  change (∫ y, cubicMollifier φ (4*T/d) (readHeight j m u+d*y)-
    cubicMollifier φ (T/d) (readHeight j m u+d*y) ∂μ) ≤ _
  refine (le_abs_self _).trans
    ((abs_cubicMollifier_affine_contrast_le hc hi hF hd hT _).trans ?_)
  simp only [ENNReal.toReal_natCast, one_mul, ← hnorm] at hcoeff
  exact (mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ 1/d)).trans_eq (by
    change (1/d)*(4*(L+2*B)*k*T^(-(1/16):ℝ)) = (4*(L+2*B)*k)*T^(-(1/16):ℝ)/d
    ring)

end Favard.TripleFreeze

namespace Favard
open TripleFreeze

/-- The triple chart bound on the exhausting compact levels of the actual
weighted cubic Fourier mass. Its constant is uniform over both split depths. -/
theorem exteriorFourierChartBound_actual : exteriorFourierChartBound := by
  intro k
  obtain ⟨L,hL⟩ := cubicBump_lipschitz
  obtain ⟨D,hD⟩ := cubicBumpFourier_lipschitz
  let B := ∫ x, cubicBump x
  let K : ℝ := 4*((D:ℝ)+2*B)*k
  have hB : 0 ≤ B := integral_nonneg cubicBump_nonneg
  have hK : 0 ≤ K := by unfold K; positivity
  have hφ (x : ℝ) : cubicBump x ∈ Icc (0:ℝ) 1 := ⟨cubicBump_nonneg x, cubicBump_le_one x⟩
  have hLip (x y : ℝ) : |cubicBump x-cubicBump y| ≤ (L:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hL.dist_le_mul x y
  have hp (x : ℝ) (hx : |x| ≤ 23) : 1 ≤ cubicBump x :=
    (cubicBump_eq_one (hx.trans (by norm_num))).ge
  have hD' (x y : ℝ) : ‖cubicBumpFourier x-cubicBumpFourier y‖ ≤ (D:ℝ)*|x-y| := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hD.dist_le_mul x y
  have hlin (j s : ℕ) (u : Snapshot j (reveal s) (reveal s)) (hu : u ∈ closeRecord (exteriorFourierLevel k) 3 j s) :=
    frozenLinContrast_le cubicBump_continuous cubicBump_integrable_complex cubicBumpFourier_integrable
      D.coe_nonneg hB hD' norm_cubicBumpFourier_le k j s u hu
  obtain ⟨C,hC,hunif⟩ := uniform_smoothingCost (G := exteriorFourierLevel k) (C := 3) (K := K)
    (R := 101) (by norm_num) cubicBump_continuous.measurable hφ L.coe_nonneg hK (by norm_num) hLip hp
    (fun _ hx => cubicBump_eq_zero hx.le) hlin
  refine ⟨C/64, by positivity, fun j s => ?_⟩
  exact (normalizedChart_le_smoothingCost (C := 3) (by norm_num)
    cubicBump cubicBump_continuous.measurable hφ hp j s).trans
    (div_le_div_of_nonneg_right (hunif j s) (by norm_num))

end Favard
