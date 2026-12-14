import Favard.RefinedMomentKernelEnvelope

/-! The common kernel mass controls the budget of angular spectral weights. -/
noncomputable section
open MeasureTheory Set
namespace Favard

/-- The translated kernel used to distribute the spectral moment across cells. -/
def refinedAngularDecay (b n : ℕ) (w : ℝ) : ℝ :=
  (4:ℝ)^b/(1+|(4:ℝ)^b*w|)^n

theorem refinedAngularDecay_nonneg (b n : ℕ) (w : ℝ) : 0 ≤ refinedAngularDecay b n w := by
  unfold refinedAngularDecay
  positivity

theorem refinedAngularDecay_continuous (b n : ℕ) :
    Continuous (refinedAngularDecay b n) := by
  unfold refinedAngularDecay
  have hm : Continuous (fun w : ℝ => 1+|(4:ℝ)^b*w|) :=
    continuous_const.add (continuous_abs.comp (continuous_const.mul continuous_id))
  apply continuous_const.div (hm.pow n)
  intro w
  exact (pow_pos (show 0 < 1+|(4:ℝ)^b*w| by positivity) n).ne'

theorem refinedAngularDecay_le (b n : ℕ) (w : ℝ) :
    refinedAngularDecay b n w ≤ (4:ℝ)^b := by
  unfold refinedAngularDecay
  exact div_le_self (by positivity)
    (one_le_pow₀ (by linarith only [abs_nonneg ((4:ℝ)^b*w)]))

theorem refinedAngularDecay_integrable (b : ℕ) {n : ℕ} (hn : 1 < n) :
    Integrable (refinedAngularDecay b n) := by
  have he : (Module.finrank ℝ ℝ : ℝ) < (n:ℝ) := by
    rw [Module.finrank_self,Nat.cast_one]
    exact_mod_cast hn
  have h := integrable_one_add_norm (μ := volume) (E := ℝ) he
  have he' (x : ℝ) : (1+‖x‖)^(-(n:ℝ)) = ((1+|x|)^n)⁻¹ := by
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs]
  simp_rw [he'] at h
  unfold refinedAngularDecay
  simpa only [div_eq_mul_inv] using (h.comp_mul_left' (R := (4:ℝ)^b) (by positivity)).const_mul ((4:ℝ)^b)

theorem refinedAngularDecay_mass (b n : ℕ) (z : ℝ) :
    (∫ w, refinedAngularDecay b n (w-z)) = ∫ w, refinedAngularDecay 0 n w := by
  let S : ℝ := 4^b
  let f : ℝ → ℝ := fun w => ((1+|w|)^n)⁻¹
  have hS : 0 < S := by dsimp [S]; positivity
  have he₁ (w : ℝ) : refinedAngularDecay b n (w-z)=S*f (S*(w-z)) := rfl
  have he₂ (w : ℝ) : refinedAngularDecay 0 n w = f w := by
    simp [refinedAngularDecay,f]
  simp_rw [he₁,he₂]
  rw [integral_const_mul,integral_sub_right_eq_self (fun w => f (S*w)) z,
    Measure.integral_comp_mul_left f S,abs_inv,abs_of_pos hS,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hS.ne',one_mul]

theorem refinedAngularDecay_mass' (b n : ℕ) (w : ℝ) :
    (∫ z, refinedAngularDecay b n (w-z)) = ∫ z, refinedAngularDecay 0 n z := by
  have he (z : ℝ) : refinedAngularDecay b n (w-z) = refinedAngularDecay b n (z-w) := by
    unfold refinedAngularDecay
    rw [show (4:ℝ)^b*(w-z)=-((4:ℝ)^b*(z-w)) by ring,abs_neg]
  simp_rw [he]
  exact refinedAngularDecay_mass b n w

theorem refinedAngularDecay_near (b n : ℕ) {z z₀ w : ℝ}
    (h : |(4:ℝ)^b*(z-z₀)| ≤ 1) :
    refinedAngularDecay b n (w-z₀) ≤ (2:ℝ)^n*refinedAngularDecay b n (w-z) := by
  let S : ℝ := 4^b
  have hS : 0 < S := by dsimp [S]; positivity
  have htri : |S*(w-z)| ≤ |S*(w-z₀)|+1 := by
    have ht := abs_sub (S*(w-z₀)) (S*(z-z₀))
    rw [show S*(w-z₀)-S*(z-z₀)=S*(w-z) by ring] at ht
    change |S*(z-z₀)| ≤ 1 at h
    linarith only [ht,h]
  have hp : (1+|S*(w-z)|)^n ≤ (2*(1+|S*(w-z₀)|))^n :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg (S*(w-z₀))]) _
  change S/(1+|S*(w-z₀)|)^n ≤ (2:ℝ)^n*(S/(1+|S*(w-z)|)^n)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow] at hp
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left hp hS.le

set_option maxHeartbeats 550000 in
/-- For any nonnegative angular input, the weighted convolution preserves
integrability and its total mass equals a fixed multiple of the input mass. -/
theorem refinedAngularDecay_convolve (b : ℕ) {n : ℕ} (hn : 1 < n) {R : ℝ → ℝ}
    (hR : Integrable R) (hR₀ : ∀ x, 0 ≤ R x) :
    let F := fun z => ∫ w, refinedAngularDecay b n (w-z)*R w
    Integrable F ∧
      (∫ z, F z) = (∫ z, refinedAngularDecay 0 n z)*(∫ w, R w) := by
  let K := refinedAngularDecay b n
  let H := fun p : ℝ × ℝ => K (p.2-p.1)*R p.2
  let P := fun p : ℝ × ℝ => K (p.2-p.1)
  have hP : Measurable P :=
    (refinedAngularDecay_continuous b n).measurable.comp (measurable_snd.sub measurable_fst)
  have hPI (w : ℝ) : Integrable (fun z => K (w-z)) :=
    ((refinedAngularDecay_integrable b hn).comp_sub_right (-w)).comp_neg.congr
      (Filter.Eventually.of_forall fun z => by
        change K (-z - -w) = K (w-z)
        rw [show -z - -w=w-z by ring])
  have hHI : Integrable H ((volume : Measure ℝ).prod volume) := by
    have hM : AEStronglyMeasurable H ((volume : Measure ℝ).prod volume) :=
      hP.aestronglyMeasurable.mul ((hR.aestronglyMeasurable).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
    apply (integrable_prod_iff' hM).mpr
    refine ⟨Filter.Eventually.of_forall fun w => ?_,?_⟩
    · change Integrable (fun z : ℝ => K (w-z)*R w) (volume : Measure ℝ)
      exact (hPI w).mul_const (R w)
    refine (hR.const_mul (∫ z, refinedAngularDecay 0 n z)).congr ?_
    exact Filter.Eventually.of_forall fun w => by
      change (∫ z, refinedAngularDecay 0 n z)*R w =
        ∫ z, ‖H (z,w)‖
      rw [← refinedAngularDecay_mass' b n w,← integral_mul_const]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z =>
        (Real.norm_of_nonneg (mul_nonneg (refinedAngularDecay_nonneg b n (w-z)) (hR₀ w))).symm
  refine ⟨hHI.integral_prod_left,?_⟩
  change (∫ z, ∫ w, H (z,w)) = _
  rw [integral_integral_swap hHI]
  dsimp only [H,K]
  simp_rw [integral_mul_const,refinedAngularDecay_mass' b n,integral_const_mul]

end Favard
