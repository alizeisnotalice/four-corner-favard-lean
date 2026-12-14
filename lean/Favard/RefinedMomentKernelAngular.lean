import Favard.RefinedMomentKernelModes
import Favard.RefinedMomentKernelCutoff

/-! Exact affine angular coordinates and reproduction of the smoothed infinite law. -/
noncomputable section
open MeasureTheory Set FourierTransform
open scoped BoundedContinuousFunction SchwartzMap
namespace Favard

private def streamBase (p : CornerStream × CornerStream) : ℝ :=
  projectionValue 0 p.1-projectionValue 0 p.2

private def streamSlope (p : CornerStream × CornerStream) : ℝ :=
  2*(projectionValue 1 p.1-projectionValue 1 p.2-streamBase p)

private theorem streamBase_measurable : Measurable streamBase :=
  ((measurable_projectionValue _).comp measurable_fst).sub
    ((measurable_projectionValue _).comp measurable_snd)

private theorem streamSlope_measurable : Measurable streamSlope :=
  measurable_const.mul (((measurable_projectionValue _).comp measurable_fst).sub
    ((measurable_projectionValue _).comp measurable_snd) |>.sub streamBase_measurable)

private theorem projectionValue_affine {t : ℝ} (ht : 0 ≤ t) (ω : CornerStream) :
    projectionValue t ω = projectionValue 0 ω +
      (t/(1+t))*(2*projectionValue 1 ω-2*projectionValue 0 ω) := by
  have hn : 1+t ≠ 0 := by positivity
  unfold projectionValue
  norm_num
  field_simp [hn]
  ring

private theorem streamSlope_ae :
    ∀ᵐ p ∂cornerStreamLaw.prod cornerStreamLaw, |streamSlope p| ≤ 4 := by
  have h (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ ω ∂cornerStreamLaw, projectionValue t ω ∈ Icc (0:ℝ) 1 := by
    have hm : MeasurePreserving (projectionValue t) cornerStreamLaw (projectionLaw t) :=
      ⟨measurable_projectionValue t,rfl⟩
    exact hm.quasiMeasurePreserving.ae (projectionLaw_ae_unit ht)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h 0 (by norm_num)),
    Measure.quasiMeasurePreserving_snd.ae (h 0 (by norm_num)),
    Measure.quasiMeasurePreserving_fst.ae (h 1 (by norm_num)),
    Measure.quasiMeasurePreserving_snd.ae (h 1 (by norm_num))] with p ha hb hc hd
  unfold streamSlope streamBase
  exact abs_le.mpr ⟨by linarith [ha.2,hb.1,hc.1,hd.2],by linarith [ha.1,hb.2,hc.2,hd.1]⟩

/-- The infinite real profile in the linearized angular coordinate `z=t/(1+t)`. -/
def refinedAngularProfile (ψ : ℝ →ᵇ ℝ) (b : ℕ) (z x : ℝ) : ℝ :=
  ∫ p : CornerStream × CornerStream,
    (4:ℝ)^b*ψ ((4:ℝ)^b*(x+streamBase p+streamSlope p*z)) ∂cornerStreamLaw.prod cornerStreamLaw

theorem refinedAngularProfile_eq_smooth (ψ : ℝ →ᵇ ℝ) (b : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    refinedAngularProfile ψ b (t/(1+t)) x = refinedSmoothProfile ψ b t x := by
  let F (p : ℝ × ℝ) := (4:ℝ)^b*ψ ((4:ℝ)^b*(x+p.1-p.2))
  have hF : Continuous F := continuous_const.mul (ψ.continuous.comp (by fun_prop))
  have hP := (measurable_projectionValue t).prodMap (measurable_projectionValue t)
  change _ = ∫ p, F p ∂(projectionLaw t).prod (projectionLaw t)
  rw [projectionLaw,Measure.map_prod_map _ _ (measurable_projectionValue t)
    (measurable_projectionValue t),integral_map hP.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    change (4:ℝ)^b*ψ ((4:ℝ)^b*(x+streamBase p+streamSlope p*(t/(1+t)))) =
      (4:ℝ)^b*ψ ((4:ℝ)^b*(x+projectionValue t p.1-projectionValue t p.2))
    rw [projectionValue_affine ht p.1,projectionValue_affine ht p.2]
    simp only [streamBase,streamSlope]
    congr 2
    ring

theorem refinedAngularProfile_joint_continuous (ψ : ℝ →ᵇ ℝ) (b : ℕ) :
    Continuous (fun zx : ℝ × ℝ => refinedAngularProfile ψ b zx.1 zx.2) := by
  let S : ℝ := 4^b
  let μ := cornerStreamLaw.prod cornerStreamLaw
  let F := fun zx : ℝ × ℝ => fun p : CornerStream × CornerStream =>
    S*ψ (S*(zx.2+streamBase p+streamSlope p*zx.1))
  change Continuous (fun zx => ∫ p, F zx p ∂μ)
  apply continuous_of_dominated (bound := fun _ => S*‖ψ‖)
  · intro zx
    have hf : Measurable (F zx) := by
      dsimp only [F]
      exact measurable_const.mul (ψ.continuous.measurable.comp
        (measurable_const.mul ((measurable_const.add streamBase_measurable).add
          (streamSlope_measurable.mul_const zx.1))))
    exact hf.aestronglyMeasurable
  · intro zx
    exact Filter.Eventually.of_forall fun p => by
      change ‖S*ψ (S*(zx.2+streamBase p+streamSlope p*zx.1))‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (by dsimp [S]; positivity)]
      exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (by dsimp [S]; positivity)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun p =>
      continuous_const.mul (ψ.continuous.comp
        (continuous_const.mul ((continuous_snd.add continuous_const).add (continuous_const.mul continuous_fst))))

set_option maxHeartbeats 800000 in
theorem refinedAngularProfile_continuous (ψ : ℝ →ᵇ ℝ) (b : ℕ) (x : ℝ) :
    Continuous (fun z => refinedAngularProfile ψ b z x) := by
  have h : Continuous (fun z : ℝ => (z,x)) := continuous_id.prodMk continuous_const
  change Continuous ((fun zx : ℝ × ℝ => refinedAngularProfile ψ b zx.1 zx.2) ∘ fun z : ℝ => (z,x))
  exact (refinedAngularProfile_joint_continuous ψ b).comp h

theorem refinedAngularProfile_norm_le (ψ : ℝ →ᵇ ℝ) (b : ℕ) (z x : ℝ) :
    ‖refinedAngularProfile ψ b z x‖ ≤ (4:ℝ)^b*‖ψ‖ := by
  unfold refinedAngularProfile
  have h := norm_integral_le_of_norm_le_const (μ:=cornerStreamLaw.prod cornerStreamLaw)
    (C:=(4:ℝ)^b*‖ψ‖) (f:=fun p => (4:ℝ)^b*ψ ((4:ℝ)^b*(x+streamBase p+streamSlope p*z)))
    (Filter.Eventually.of_forall fun p => by
      rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (4:ℝ)^b)]
      exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (by positivity))
  simpa only [probReal_univ,mul_one] using h

/-- The affine averaging preserves the uniform spatial absolute integral bound. -/
theorem refinedAngularProfile_L1 (ψ : ℝ →ᵇ ℝ) (hψ : Integrable (ψ : ℝ → ℝ))
    (b : ℕ) (z : ℝ) :
    Integrable (refinedAngularProfile ψ b z) ∧
      (∫ x, ‖refinedAngularProfile ψ b z x‖) ≤ ∫ x, ‖ψ x‖ := by
  let S : ℝ := 4^b
  have hS : 0 < S := by dsimp [S]; positivity
  let μ := cornerStreamLaw.prod cornerStreamLaw
  let shift (p : CornerStream × CornerStream) := streamBase p+streamSlope p*z
  let F := fun p : (CornerStream × CornerStream) × ℝ => S*ψ (S*(p.2+shift p.1))
  have hF₀ : Measurable F := by
    dsimp only [F]
    exact measurable_const.mul (ψ.continuous.measurable.comp (measurable_const.mul
      (measurable_snd.add ((streamBase_measurable.add (streamSlope_measurable.mul_const z)).comp measurable_fst))))
  have hRow (p : CornerStream × CornerStream) : Integrable (fun x => F (p,x)) :=
    ((hψ.comp_mul_left' hS.ne').comp_add_right (shift p)).const_mul S
  have hMass (p : CornerStream × CornerStream) : (∫ x, ‖F (p,x)‖) = ∫ x, ‖ψ x‖ := by
    change (∫ x, ‖S*ψ (S*(x+shift p))‖) = _
    simp_rw [norm_mul,Real.norm_of_nonneg hS.le]
    rw [integral_const_mul,integral_add_right_eq_self (fun u => ‖ψ (S*u)‖),
      Measure.integral_comp_mul_left (fun u => ‖ψ u‖) S,abs_inv,abs_of_pos hS]
    simp only [smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hS.ne',one_mul]
  have hF : Integrable F (μ.prod volume) :=
    (integrable_prod_iff hF₀.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hRow,
        (integrable_const _).congr (Filter.Eventually.of_forall fun p => (hMass p).symm)⟩
  have he (x : ℝ) : (∫ p, F (p,x) ∂μ) = refinedAngularProfile ψ b z x := by
    unfold refinedAngularProfile
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp [F,shift,S]; congr 2; ring
  refine ⟨hF.integral_prod_right.congr (Filter.Eventually.of_forall he), ?_⟩
  calc
    _ ≤ ∫ x, ∫ p, ‖F (p,x)‖ ∂μ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hF.norm.integral_prod_right
      (Filter.Eventually.of_forall fun x => by
        change ‖refinedAngularProfile ψ b z x‖ ≤ _
        rw [← he x]
        exact norm_integral_le_integral_norm _)
    _ = ∫ p, ∫ x, ‖F (p,x)‖ ∂volume ∂μ :=
      (integral_integral_swap (f := fun p x => ‖F (p,x)‖) hF.norm).symm
    _ = _ := by simp_rw [hMass,integral_const,probReal_univ,smul_eq_mul,one_mul]

/-- Actual reproduction of a smoothed infinite profile from an ordinary
Fourier plateau. The plateau radius accounts for all affine stream slopes. -/
theorem refinedAngularProfile_reproduced (ψ : ℝ →ᵇ ℝ) {k : ℝ → ℂ} (hk : Measurable k) (hkI : Integrable k)
    (hInv : ∀ v, (ψ v : ℂ) = 𝓕⁻ k v)
    {R : ℝ} (hR : 0 ≤ R) (hkoff : ∀ ξ, R < |ξ| → k ξ = 0)
    {K : ℝ → ℝ} (hK : Measurable K) (hKI : Integrable K)
    (b : ℕ) (hPlateau : ∀ r, |r| ≤ 4*(4:ℝ)^b*R → 𝓕 (fun w => (K w : ℂ)) r = 1)
    (z x : ℝ) :
    (∫ w, K (z-w)*refinedAngularProfile ψ b w x) = refinedAngularProfile ψ b z x := by
  let S : ℝ := 4^b
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let μ := cornerStreamLaw.prod cornerStreamLaw
  let F := fun p : ℝ × (CornerStream × CornerStream) =>
    K (z-p.1)*(S*ψ (S*(x+streamBase p.2+streamSlope p.2*p.1)))
  have hKz : Integrable (fun w => K (z-w)) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      (hKI.comp_add_left z).comp_mul_left' (R := -1) (by norm_num)
  have hF₀ : Measurable F := by
    dsimp only [F]
    exact (hK.comp (by fun_prop)).mul (measurable_const.mul
      (ψ.continuous.measurable.comp (measurable_const.mul
        (((measurable_const.add (streamBase_measurable.comp measurable_snd)).add
          ((streamSlope_measurable.comp measurable_snd).mul measurable_fst))))))
  have hF : Integrable F ((volume : Measure ℝ).prod μ) :=
    (hKz.norm.comp_fst μ |>.const_mul (S*‖ψ‖)).mono' hF₀.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        change ‖K (z-p.1)*(S*ψ (S*(x+streamBase p.2+streamSlope p.2*p.1)))‖ ≤ _
        rw [norm_mul,norm_mul,Real.norm_of_nonneg hS,mul_comm (S*‖ψ‖)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) hS) (norm_nonneg _))
  change _ = ∫ p : CornerStream × CornerStream, S*ψ (S*(x+streamBase p+streamSlope p*z)) ∂μ
  calc
    _ = ∫ w, ∫ p, F (w,p) ∂μ := by simp_rw [F,refinedAngularProfile,integral_const_mul]; rfl
    _ = ∫ p, ∫ w, F (w,p) ∂volume ∂μ :=
      integral_integral_swap (f := fun w p => F (w,p)) hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [streamSlope_ae] with p hp
      let a := S*streamSlope p
      let c := S*(x+streamBase p)
      have h (w : ℝ) : S*(x+streamBase p+streamSlope p*w) = c+a*w := by dsimp [a,c]; ring
      have hFreq : R*|a| ≤ 4*S*R := by
        dsimp only [a]
        rw [abs_mul,abs_of_nonneg hS]
        nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hR hS)]
      have hRep := refined_reproduce_inverse_affine hk hkI
        (Complex.continuous_ofReal.measurable.comp hK)
        (Complex.ofRealLI.toContinuousLinearMap.integrable_comp hKI)
        hInv hkoff (a := a) (fun r hr => hPlateau r (hr.trans hFreq)) z c
      have hReal : (∫ w, K (z-w)*ψ (c+a*w)) = ψ (c+a*z) := by
        apply Complex.ofReal_injective
        calc
          _ = ∫ w, (K (z-w) : ℂ)*(ψ (c+a*w) : ℂ) := by
            simpa only [Function.comp_apply,Complex.ofRealLI_apply,Complex.ofReal_mul] using
              (Complex.ofRealLI.integral_comp_comm (μ := volume) (fun w : ℝ => K (z-w)*ψ (c+a*w))).symm
          _ = _ := by simpa only [Function.comp_apply] using hRep
      change (∫ w, F (w,p)) = S*ψ (S*(x+streamBase p+streamSlope p*z))
      simp_rw [F,h]
      simp_rw [show ∀ w : ℝ, K (z-w)*(S*ψ (c+a*w)) = S*(K (z-w)*ψ (c+a*w)) from fun w => by ring,
        integral_const_mul,hReal]

end Favard
