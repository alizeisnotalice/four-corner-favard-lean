import Favard.RefinedMomentKernelEnvelope
import Favard.RefinedMomentKernelChosen

/-! The actual bounded angular reproducer supplies the spatial square envelope. -/
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Favard

private theorem refinedAngularIncrement_joint_continuous (ψ : ℝ →ᵇ ℝ) (b : ℕ) :
    Continuous (fun p : ℝ × ℝ => refinedAngularIncrement ψ b p.1 p.2) :=
  (refinedAngularProfile_joint_continuous ψ (b+1)).sub (refinedAngularProfile_joint_continuous ψ b)

private theorem refinedAngularIncrement_norm_bound (ψ : ℝ →ᵇ ℝ) (b : ℕ) (w x : ℝ) :
    ‖refinedAngularIncrement ψ b w x‖ ≤ ((4:ℝ)^(b+1)+(4:ℝ)^b)*‖ψ‖ := by
  unfold refinedAngularIncrement
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (refinedAngularProfile_norm_le ψ (b+1) w x) (refinedAngularProfile_norm_le ψ b w x))

theorem refinedAngularIncrement_L2 (ψ : ℝ →ᵇ ℝ) (hψ : Integrable (ψ : ℝ → ℝ))
    (b : ℕ) (w : ℝ) :
    Integrable (fun x => (refinedAngularIncrement ψ b w x)^2) ∧
      (∫ x, (refinedAngularIncrement ψ b w x)^2) ≤
        (((4:ℝ)^(b+1)+(4:ℝ)^b)*‖ψ‖)*(2*∫ x, ‖ψ x‖) := by
  let H := refinedAngularIncrement ψ b w
  let B := ((4:ℝ)^(b+1)+(4:ℝ)^b)*‖ψ‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨h₁,h₁b⟩ := refinedAngularProfile_L1 ψ hψ (b+1) w
  obtain ⟨h₂,h₂b⟩ := refinedAngularProfile_L1 ψ hψ b w
  have hH : Integrable H := h₁.sub h₂
  have hnorm (x) : ‖H x‖ ≤ B := refinedAngularIncrement_norm_bound ψ b w x
  have hpt (x) : H x^2 ≤ B*‖H x‖ := by
    have hx := hnorm x
    rw [Real.norm_eq_abs] at hx ⊢
    simpa only [← pow_two,sq_abs] using mul_le_mul_of_nonneg_right hx (abs_nonneg (H x))
  have hI : Integrable (fun x => H x^2) :=
    (hH.norm.const_mul B).mono' (hH.aemeasurable.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpt x)
  have hAbs : (∫ x, ‖H x‖) ≤ 2*∫ x, ‖ψ x‖ := by
    have h := integral_mono_ae hH.norm (h₁.norm.add h₂.norm)
      (Filter.Eventually.of_forall fun x => norm_sub_le (refinedAngularProfile ψ (b+1) w x)
        (refinedAngularProfile ψ b w x))
    change _ ≤ ∫ x, ‖refinedAngularProfile ψ (b+1) w x‖+‖refinedAngularProfile ψ b w x‖ at h
    rw [integral_add h₁.norm h₂.norm] at h
    linarith only [h,h₁b,h₂b]
  refine ⟨hI,?_⟩
  have h := integral_mono_ae hI (hH.norm.const_mul B) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hAbs hB)

/-- The actual smoothed angular increment has an integrable spatial square envelope
on every (4^{-b})-bin. Its integrated envelope is exactly the kernel-weighted
spatial square integral, up to the common angular kernel mass. -/
theorem refinedChosenAngularBin_majorant (b m : ℕ) (hm : 1 < m) (z₀ : ℝ) :
    let P := refinedReproducerWeight (1/8) (by norm_num) b m z₀
    let H := refinedAngularIncrement refinedChosenTest b
    let G := fun x => (∫ w, P w) * ∫ w, P w*(H w x)^2
    Integrable G ∧ (∀ x, 0 ≤ G x) ∧
      (∀ z, |(4:ℝ)^b*(z-z₀)| ≤ 1 → ∀ x, (H z x)^2 ≤ G x) ∧
      (∫ x, G x) = (∫ w, P w) * ∫ w, P w*(∫ x, (H w x)^2) := by
  let P := refinedReproducerWeight (1/8) (by norm_num) b m z₀
  let H := refinedAngularIncrement refinedChosenTest b
  let B := ((4:ℝ)^(b+1)+(4:ℝ)^b)*‖refinedChosenTest‖
  let L := ∫ x, ‖refinedChosenTest x‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hPM : Measurable P := (refinedReproducerWeight_continuous _ _ _ _ _).measurable
  have hP : ∀ w, 0 ≤ P w := refinedReproducerWeight_nonneg _ _ _ _ _
  have hPI : Integrable P := refinedReproducerWeight_integrable _ _ _ hm _
  have hcont : Continuous (fun p : ℝ × ℝ => H p.1 p.2) :=
    refinedAngularIncrement_joint_continuous refinedChosenTest b
  have hHM (x : ℝ) : Measurable (fun w => H w x) :=
    (hcont.comp (continuous_id.prodMk continuous_const)).measurable
  have hBk (w x : ℝ) : (H w x)^2 ≤ B^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (H w x)) (refinedAngularIncrement_norm_bound refinedChosenTest b w x) 2
  have hJ (x : ℝ) : Integrable (fun w => P w*(H w x)^2) := by
    apply (hPI.const_mul (B^2)).mono' (hPM.mul ((hHM x).pow_const 2)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun w => by
      change ‖P w*(H w x)^2‖ ≤ B^2*P w
      rw [Real.norm_of_nonneg (mul_nonneg (hP w) (sq_nonneg _)),mul_comm (B^2)]
      exact mul_le_mul_of_nonneg_left (hBk w x) (hP w)
  let F := fun p : ℝ × ℝ => P p.1*(H p.1 p.2)^2
  have hFM : Measurable F := (hPM.comp measurable_fst).mul (hcont.measurable.pow_const 2)
  have hFr (w : ℝ) : Integrable (fun x => (H w x)^2) ∧
      (∫ x, (H w x)^2) ≤ B*(2*L) :=
    refinedAngularIncrement_L2 refinedChosenTest refinedChosenProfile.integrable b w
  have hJoint' : Integrable F ((volume:Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hFM.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun w => (hFr w).1.const_mul (P w)), ?_⟩
    have hME : AEStronglyMeasurable (fun w => ∫ x, ‖F (w,x)‖) volume :=
      hFM.aestronglyMeasurable.norm.integral_prod_right'
    refine (hPI.const_mul (B*(2*L))).mono' hME ?_
    exact Filter.Eventually.of_forall fun w => by
      change ‖∫ x, ‖P w*(H w x)^2‖‖ ≤ B*(2*L)*P w
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [Real.norm_of_nonneg (mul_nonneg (hP w) (sq_nonneg _)),integral_const_mul]
      rw [mul_comm (B*(2*L))]
      exact mul_le_mul_of_nonneg_left (hFr w).2 (hP w)
  have hJoint : Integrable (fun p : ℝ × ℝ => P p.2*(H p.2 p.1)^2)
      ((volume:Measure ℝ).prod volume) := hJoint'.swap
  let I := {z : ℝ | |(4:ℝ)^b*(z-z₀)| ≤ 1}
  let K := fun z w => refinedScaledReproducer (1/8) (by norm_num) b (z-w)
  have hK (z : ℝ) (hz : z ∈ I) (w : ℝ) : |K z w| ≤ P w :=
    refinedScaledReproducer_le_weight _ _ b m hz
  have hRep (z : ℝ) (_ : z ∈ I) (x : ℝ) : H z x = ∫ w, K z w*H w x :=
    (refinedChosenAngularIncrement_reproduced b z x).symm
  exact refined_reproduction_majorant (integral_nonneg hP) hP hPI le_rfl
    (fun x => (hHM x).aemeasurable) hJ hJoint hK hRep

end Favard
