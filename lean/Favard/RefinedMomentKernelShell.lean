import Favard.RefinedMomentKernelCharacteristic
import Favard.RefinedMomentKernelCutoff
import Favard.RefinedMomentKernelJacobian
import Favard.PeriodBand

/-! The period envelope and Jacobian give actual angular shell power decay. -/
noncomputable section
open MeasureTheory Set Finset
open scoped BoundedContinuousFunction ContDiff SchwartzMap
namespace Favard

private theorem refinedSpectrumWeight_periodic : Function.Periodic refinedSpectrumWeight (2*Real.pi) := by
  intro x
  unfold refinedSpectrumWeight
  rw [show (x+2*Real.pi)/2=x/2+Real.pi by ring,Real.cos_add_pi,neg_sq]

private theorem refinedFinitePowerEnvelope_periodic (n : ℕ) :
    Function.Periodic (refinedFinitePowerEnvelope n) ((4:ℝ)^n/3) := by
  intro y
  unfold refinedFinitePowerEnvelope
  apply prod_congr rfl
  intro j _
  have h : 2*Real.pi*((4:ℝ)^j*(3*(y+(4:ℝ)^n/3)/(4:ℝ)^n)) =
      2*Real.pi*((4:ℝ)^j*(3*y/(4:ℝ)^n))+(4^j:ℕ)*(2*Real.pi) := by
    push_cast
    field_simp <;> ring
  rw [h]
  exact (refinedSpectrumWeight_periodic.nat_mul (4^j)) _

private theorem refinedFinitePowerEnvelope_smooth (n : ℕ) :
    ContDiff ℝ ∞ (refinedFinitePowerEnvelope n) := by
  unfold refinedFinitePowerEnvelope
  apply contDiff_prod
  intro j _
  unfold refinedSpectrumWeight refinedSpectrumPoly
  fun_prop

private theorem refinedFinitePowerEnvelope_period_bound (n : ℕ) :
    (∫ y in (0:ℝ)..((4:ℝ)^n/3), refinedFinitePowerEnvelope n y) ≤
      ((4:ℝ)^n/3)*(4*(847/2500:ℝ)^n) := by
  let S : ℝ := (4:ℝ)^n/3
  have hS : 0 < S := by dsimp [S]; positivity
  let P := fun x => ∏ j ∈ range n, refinedSpectrumWeight (2*Real.pi*((4:ℝ)^j*x))
  have h (y : ℝ) : refinedFinitePowerEnvelope n y = P (S⁻¹*y) := by
    unfold refinedFinitePowerEnvelope
    dsimp only [P]
    apply prod_congr rfl
    intro j _
    rw [show 3*y/(4:ℝ)^n=S⁻¹*y by dsimp [S]; field_simp]
  change (∫ y in (0:ℝ)..S, refinedFinitePowerEnvelope n y) ≤ _
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left P (inv_ne_zero hS.ne'),inv_inv,mul_zero,
    inv_mul_cancel₀ hS.ne',smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (refinedSpectrum_product_gain n) hS.le

private def refinedShellFactorSchwartz (n : ℕ) : 𝓢(ℝ, ℝ) := by
  let D : ℝ := 4^(n+1)
  apply HasCompactSupport.toSchwartzMap (f := fun x => refinedCutoffProfile D x*refinedFinitePowerEnvelope n x)
  · apply HasCompactSupport.intro (isCompact_Icc (a:=-(D+1)) (b:=D+1))
    intro x hx
    rw [refinedCutoffProfile_off (show 0 ≤ D by dsimp [D]; positivity)
      (le_of_not_ge fun h => hx (abs_le.mp h)),zero_mul]
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (refinedFinitePowerEnvelope_smooth n)

private abbrev shellFactor (n : ℕ) : ℝ →ᵇ ℝ := (refinedShellFactorSchwartz n).toBoundedContinuousFunction

private theorem shellFactor_nonneg (n : ℕ) (x : ℝ) : 0 ≤ shellFactor n x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (refinedFinitePowerEnvelope_nonneg n x)

private theorem shellFactor_eq (n : ℕ) {x : ℝ} (hx : |x| ≤ (4:ℝ)^(n+1)) :
    shellFactor n x = refinedFinitePowerEnvelope n x := by
  change refinedCutoffProfile ((4:ℝ)^(n+1)) x*refinedFinitePowerEnvelope n x = _
  rw [refinedCutoffProfile_plateau (by positivity) hx,one_mul]

private theorem shellFactor_integral (n : ℕ) :
    (∫ x, shellFactor n x) ≤ 80*(4:ℝ)^n*(847/2500:ℝ)^n := by
  let D : ℝ := 4^(n+1)
  let T : ℝ := (4:ℝ)^n/3
  let S : ℝ := 2*(D+1)
  let M : ℝ := (847/2500:ℝ)^n
  have hT : 0 < T := by dsimp [T]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hTS : T ≤ S := by dsimp only [T,S,D]; rw [pow_succ]; linarith only [(by positivity : 0 ≤ (4:ℝ)^n)]
  have hpos : 0 ≤ M := by dsimp [M]; positivity
  have hlarge : 1 ≤ (4:ℝ)^n := one_le_pow₀ (by norm_num)
  have hSS : S ≤ 10*(4:ℝ)^n := by dsimp only [S,D]; rw [pow_succ]; linarith only [hlarge]
  have hoff (z : ℝ) (hz : z ∉ Icc (-(D+1)) (D+1)) : shellFactor n z = 0 := by
    change refinedCutoffProfile D z*refinedFinitePowerEnvelope n z = 0
    rw [refinedCutoffProfile_off hD (le_of_not_ge fun h => hz (abs_le.mp h)),zero_mul]
  have hi : Integrable (shellFactor n : ℝ → ℝ) := (refinedShellFactorSchwartz n).integrable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  calc
    _ ≤ ∫ x in Icc (-(D+1)) (D+1), refinedFinitePowerEnvelope n x := by
      apply setIntegral_mono_on hi.integrableOn
        ((refinedFinitePowerEnvelope_smooth n).continuous.integrableOn_Icc) measurableSet_Icc
      intro x _
      change refinedCutoffProfile D x*refinedFinitePowerEnvelope n x ≤ _
      exact mul_le_of_le_one_left (refinedFinitePowerEnvelope_nonneg _ _) (Real.smoothTransition.le_one _)
    _ = ∫ x in (-(D+1))..(-(D+1)+S), refinedFinitePowerEnvelope n x := by
      rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith : -(D+1) ≤ -(D+1)+S),
        show -(D+1)+S=D+1 by dsimp only [S]; ring]
    _ ≤ (2*S/T)*(∫ x in (0:ℝ)..T, refinedFinitePowerEnvelope n x) :=
      periodic_integral_le hT hTS (refinedFinitePowerEnvelope_periodic n)
        (refinedFinitePowerEnvelope_smooth n).continuous (refinedFinitePowerEnvelope_nonneg n) _
    _ ≤ (2*S/T)*(T*(4*M)) := mul_le_mul_of_nonneg_left
      (refinedFinitePowerEnvelope_period_bound n) (by positivity)
    _ = 8*S*M := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hSS]) hpos

/-- The actual infinite projected difference power on a positive-frequency
shell decays at the (5/2) rate, integrated over the full angular window. -/
theorem refinedDiffMultiplier_positive_shell_power (n : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1/2) :
    (∫ ξ in Ioc ((4:ℝ)^n) ((4:ℝ)^(n+1)),
      ∫ z in Ioc a b, refinedDiffMultiplier (z/(1-z)) ξ^(5/2:ℝ)) ≤
      6400*(4*(847/2500:ℝ)^2)^n := by
  let f := shellFactor n
  let A : ℝ := 4^n
  let D : ℝ := 4^(n+1)
  have hf : Integrable (f : ℝ → ℝ) := (refinedShellFactorSchwartz n).integrable
  have hA : 0 < A := by dsimp [A]; positivity
  have hAD : A ≤ D := by dsimp [A,D]; rw [pow_succ]; linarith only [hA]
  have hp (ξ : ℝ) (hξ : ξ ∈ Ioc A D) (z : ℝ) (hz : z ∈ Ioc a b) :
      refinedDiffMultiplier (z/(1-z)) ξ^(5/2:ℝ) ≤ f ((1-z)*ξ)*f (z*ξ) := by
    have hz₀ : 0 ≤ z := ha.trans hz.1.le
    have hz₁ : z < 1 := (hz.2.trans hb).trans_lt (by norm_num)
    have hξ₀ : 0 ≤ ξ := hA.le.trans hξ.1.le
    have ht : 0 ≤ z/(1-z) := div_nonneg hz₀ (by linarith)
    have he : z/(1-z)/(1+z/(1-z)) = z := by field_simp; ring
    have h := refinedDiffMultiplier_power_envelope ht n ξ
    rw [he] at h
    have hx : |(1-z)*ξ| ≤ D := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) hξ₀)]
      exact (mul_le_of_le_one_left hξ₀ (by linarith)).trans hξ.2
    have hy : |z*ξ| ≤ D := by
      rw [abs_of_nonneg (mul_nonneg hz₀ hξ₀)]
      exact (mul_le_of_le_one_left hξ₀ hz₁.le).trans hξ.2
    change _ ≤ shellFactor n ((1-z)*ξ)*shellFactor n (z*ξ)
    rwa [shellFactor_eq n hx,shellFactor_eq n hy]
  have hF (ξ : ℝ) : IntegrableOn (fun z => f ((1-z)*ξ)*f (z*ξ)) (Ioc a b) :=
    (((f.continuous.comp (by fun_prop)).mul (f.continuous.comp (by fun_prop))).intervalIntegrable _ _).1
  let μ := volume.restrict (Ioc a b)
  have hG : Continuous (fun ξ => ∫ z in Ioc a b, f ((1-z)*ξ)*f (z*ξ)) := by
    change Continuous (fun ξ : ℝ => ∫ z, f ((1-z)*ξ)*f (z*ξ) ∂μ)
    apply continuous_of_dominated (bound := fun _ => ‖f‖*‖f‖)
    · intro ξ
      exact ((f.continuous.comp (by fun_prop)).mul (f.continuous.comp (by fun_prop))).aestronglyMeasurable
    · intro ξ
      exact Filter.Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun z =>
        (f.continuous.comp (continuous_const.mul continuous_id)).mul
          (f.continuous.comp (continuous_const.mul continuous_id))
  have hGint : IntegrableOn (fun ξ => ∫ z in Ioc a b, f ((1-z)*ξ)*f (z*ξ)) (Ioc A D) :=
    (hG.intervalIntegrable A D).1
  have hbound (ξ : ℝ) (hξ : ξ ∈ Ioc A D) :
      (∫ z in Ioc a b, refinedDiffMultiplier (z/(1-z)) ξ^(5/2:ℝ)) ≤
        ∫ z in Ioc a b, f ((1-z)*ξ)*f (z*ξ) := by
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (refinedDiffMultiplier_nonneg _ _) _)
      (hF ξ)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun z hz => hp ξ hξ z hz
  have hM : 0 ≤ ∫ u, f u := integral_nonneg (shellFactor_nonneg n)
  calc
    _ ≤ ∫ ξ in Ioc A D, ∫ z in Ioc a b, f ((1-z)*ξ)*f (z*ξ) :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun ξ => integral_nonneg fun z =>
          Real.rpow_nonneg (refinedDiffMultiplier_nonneg _ _) _)
        hGint ((ae_restrict_mem measurableSet_Ioc).mono hbound)
    _ ≤ A⁻¹*((∫ u, f u)*(∫ v, f v)) :=
      refined_spectral_shell_jacobian f f hf hf (shellFactor_nonneg n) (shellFactor_nonneg n) hA hab
    _ ≤ A⁻¹*(80*(4:ℝ)^n*(847/2500:ℝ)^n*(80*(4:ℝ)^n*(847/2500:ℝ)^n)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hA.le)
      exact mul_le_mul (shellFactor_integral n) (shellFactor_integral n) hM (by positivity)
    _ = _ := by
      dsimp [A]
      rw [mul_pow,show ((847/2500:ℝ)^2)^n=((847/2500:ℝ)^n)^2 from pow_right_comm _ _ _]
      field_simp <;> ring

end Favard
