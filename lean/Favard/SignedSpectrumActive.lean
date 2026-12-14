import Favard.SignedSpectrumAngularMean
import Favard.SignedTripleSpread

/-! The frozen frequency mass averaged at the active prefix angles. -/
noncomputable section
open MeasureTheory Set Finset
open scoped Classical BigOperators
namespace Favard.TripleGeometry

/-- Equation (7) under the window-occupancy estimate furnished by the two
independent prefix windows. Only their uniform occupancy constant is used. -/
theorem signedLowMass_active {ι : Type*} [Fintype ι] (b k : ℕ) {g : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/4) (x y : ι → Axis) (A : ι → Prop)
    (hx : ∀ i, A i → (x i).Admissible g) (hy : ∀ i, A i → (y i).Admissible g)
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hscale : d ≤ 64*((4:ℝ)^b)^(-3:ℝ))
    {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc (1/4:ℝ) (3/4))
    (hwin : ∀ i, A i → spreadWindow d (zZero g (x i) (y i)) ⊆ I)
    (hoccup : ∀ z ∈ I,
      (𝔼 i, spreadHit d (zZero g (x i) (y i)) (A i) z) ≤ C*d^2) :
    (𝔼 i, if A i then d⁻¹*(1+signedLowMass ((4:ℝ)^b)
      (frozenTailCharacteristic b b (k+b) 1 (-(1-g*r g (x i) (y i)))
        (-r g (x i) (y i)) (zZero g (x i) (y i)))) else 0) ≤
      (C/2)*(4*cubicSpectrumConstant + (1+3072*Real.pi)/2) := by
  classical
  let J : Set ℝ := Set.Icc (1/4:ℝ) (3/4)
  let f (z : ℝ) := 4*cubicAngularMass b z + (1+3072*Real.pi)
  let c (i : ι) := zZero g (x i) (y i)
  have hi₁ : IntegrableOn (fun z => 4*cubicAngularMass b z) J := (cubicAngularMass_integrable b).const_mul 4
  have hi₂ : IntegrableOn (fun _ : ℝ => 1+3072*Real.pi) J := integrable_const _
  have hf : IntegrableOn f J := hi₁.add hi₂
  have hn (z : ℝ) : 0 ≤ f z := by dsimp [f]; positivity [cubicAngularMass_nonneg b z,Real.pi_pos]
  have hmean : (∫ z in J, f z) ≤ 4*cubicSpectrumConstant + (1+3072*Real.pi)/2 := by
    change (∫ z in J, 4*cubicAngularMass b z+(1+3072*Real.pi)) ≤ _
    rw [integral_add hi₁ hi₂,integral_const_mul,setIntegral_const,smul_eq_mul]
    change 4*(∫ z in Icc (1/4:ℝ) (3/4), cubicAngularMass b z)+
      volume.real (Icc (1/4:ℝ) (3/4))*(1+3072*Real.pi) ≤ _
    rw [Real.volume_real_Icc_of_le (by norm_num : (1/4:ℝ) ≤ 3/4)]
    linarith only [cubicAngularMass_integral b]
  calc
    _ ≤ 𝔼 i, if A i then d⁻¹*((∫ z in spreadWindow d (c i), f z)/(2*d)) else 0 := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      by_cases hA : A i
      · simp only [hA,if_true]
        exact mul_le_mul_of_nonneg_left (signedLowMass_chart_window b k hg hg' (hx i hA) (hy i hA)
          hd hscale ((hwin i hA).trans hsub)) (by positivity)
      · simp only [hA,if_false,le_refl]
    _ ≤ (C/2)*(∫ z in I, f z) :=
      signedPrefix_spread_bound hd c A I hI (hf.mono_set hsub) (fun z _ => hn z) hwin hoccup
    _ ≤ (C/2)*(∫ z in J, f z) := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hf (ae_of_all _ hn) (ae_of_all _ fun z hz => hsub hz)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity)

end Favard.TripleGeometry
