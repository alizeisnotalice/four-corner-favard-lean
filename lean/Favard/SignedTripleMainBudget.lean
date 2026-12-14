import Favard.SignedTripleMain
import Favard.RareCountsPairs

/-! Exact identification of the short contribution's linear and factorial
budgets with the original positive birth and death counts. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.SignedTripleMain
open TripleGeometry TriplePatterns

private theorem integrable_weighted_pulse_test (e : Bool) (n : ℕ) {W P : ℝ → ℝ} {U C : ℝ}
    (hW : Measurable W) (hP : Measurable P) (hP0 : P 0=0)
    (hSupp : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0)
    (hWb : ∀ z, |W z| ≤ U)
    (hPb : ∀ x, |x| ≤ (4:ℝ)^n → |P x| ≤ C) :
    Integrable (fun z => W z * (∫ x, P (pulse e n (bandSlope z) x))) := by
  let F (p : ℝ × ℝ) := W p.1*P (pulse e n (bandSlope p.1) p.2)
  let K := Icc (1/3:ℝ) (1/2) ×ˢ Icc (0:ℝ) 1
  have hF : Measurable F := by
    have h : Measurable (fun p : ℝ × ℝ => (bandSlope p.1,p.2)) := by unfold bandSlope; fun_prop
    have hj : Measurable (fun p : ℝ × ℝ => pulse e n (bandSlope p.1) p.2) := by
      simpa only [Function.comp_def] using (measurable_pulse_joint e n).comp h
    exact (hW.comp measurable_fst).mul (hP.comp hj)
  have hI : IntegrableOn F K (volume.prod volume) := by
    refine Measure.integrableOn_of_bounded ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
      hF.aestronglyMeasurable (M := U*C) ?_
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    apply ae_of_all
    intro p hp
    have hz := slope_facts hp.1
    have hj : |pulse e n (bandSlope p.1) p.2| ≤ (4:ℝ)^n :=
      (abs_pulse_le e n _ _).trans ((pulse_majorant_le_Z hz.1 hz.2.1 _ _).trans (Z_le_pow ..))
    rw [Real.norm_eq_abs]
    change |W p.1*P (pulse e n (bandSlope p.1) p.2)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hWb _) (hPb _ hj) (abs_nonneg _) ((abs_nonneg (W p.1)).trans (hWb p.1))
  have hI' : Integrable F (volume.prod volume) := by
    apply hI.integrable_of_forall_notMem_eq_zero
    intro p hp
    by_cases hp₁ : p.1 ∈ Icc (1/3:ℝ) (1/2)
    · have hp₂ : p.2 ∉ Icc (0:ℝ) 1 := fun h => hp ⟨hp₁,h⟩
      have hz := slope_facts hp₁
      simp only [F,pulse_off hz.1 hz.2.1 e n hp₂,hP0,mul_zero]
    · simp only [F,hSupp _ hp₁,zero_mul]
  refine hI'.integral_prod_left.congr (ae_of_all _ fun z => ?_)
  change (∫ x, W z*P (pulse e n (bandSlope z) x)) = W z*(∫ x, P (pulse e n (bandSlope z) x))
  exact integral_const_mul _ _

theorem integrable_angularMass (n : ℕ) {W : ℝ → ℝ} {U : ℝ} (hW : Measurable W)
    (hSupp : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0) (hWb : ∀ z, |W z| ≤ U) :
    Integrable (angularMass n W) :=
  integrable_weighted_pulse_test true n (P := id) (C := (4:ℝ)^n) hW measurable_id
    rfl hSupp hWb (fun _ hx => hx)

theorem integrable_angularPairs (n : ℕ) {W : ℝ → ℝ} {U : ℝ} (hW : Measurable W)
    (hSupp : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0) (hWb : ∀ z, |W z| ≤ U) :
    Integrable (angularPairs n W) := by
  apply integrable_weighted_pulse_test true n (P := fun x => x*(x-1)) hW
    (show Measurable (fun x : ℝ => x*(x-1)) by fun_prop)
    (by norm_num) hSupp hWb (C := (4:ℝ)^n*((4:ℝ)^n+1))
  intro x hx
  rw [abs_mul]
  have h : |x-1| ≤ (4:ℝ)^n+1 :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith only [hx])
  exact mul_le_mul hx h (abs_nonneg _) (by positivity)


theorem integrable_weightedMoment (n : ℕ) {W : ℝ → ℝ} {U : ℝ} (hW : Measurable W)
    (hSupp : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0) (hWb : ∀ z, |W z| ≤ U) :
    Integrable (fun z => W z*(∫ x, |signedChange n (bandSlope z) x|^3)) := by
  let P (r : ℝ) := |r|^3
  have hP : Measurable P := by unfold P; fun_prop
  have hi := integrable_weighted_pulse_test false n (P := P) (C := ((4:ℝ)^n)^3)
    hW hP (by norm_num [P]) hSupp hWb (fun x hx => by
      rw [show |P x| = |x|^3 by unfold P; exact abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _)
  refine hi.congr (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ Icc (1/3:ℝ) (1/2)
  · have heq : (fun x => P (pulse false n (bandSlope z) x)) =ᵐ[volume]
        (fun x => |signedChange n (bandSlope z) x|^3) := by
      filter_upwards [pulse_signed_eq n (slope_facts hz).1] with x hx
      change |pulse false n (bandSlope z) x|^3 = |signedChange n (bandSlope z) x|^3
      rw [hx]
    exact congrArg (fun r : ℝ => W z*r) (integral_congr_ae heq)
  · change W z*(∫ x, P (pulse false n (bandSlope z) x)) =
      W z*(∫ x, |signedChange n (bandSlope z) x|^3)
    rw [hSupp z hz,zero_mul,zero_mul]

def enlargedShell (a : ℝ) : Set ℝ := Icc (1/3+a/10) (1/3+2*a)

theorem enlargedShell_sub {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/32) :
    enlargedShell a ⊆ Icc (1/3:ℝ) (1/2) := by
  intro z hz
  exact ⟨by linarith only [ha,hz.1],by linarith only [ha',hz.2]⟩

theorem angularMass_bound (n : ℕ) {a U : ℝ} (ha : 0 < a) (ha' : a ≤ 1/32)
    (hU : 0 ≤ U) {W : ℝ → ℝ} (hW : ∀ z ∈ enlargedShell a, 0 ≤ W z ∧ W z ≤ U/a)
    (hSupp : ∀ z ∉ enlargedShell a, W z=0) :
    (∫ z, angularMass n W z) ≤ 12*U*a := by
  let J := enlargedShell a
  have hJ : MeasurableSet J := measurableSet_Icc
  have hs : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0 :=
    fun z hz => hSupp z (fun h => hz (enlargedShell_sub ha.le ha' h))
  have he : (∫ z, angularMass n W z) = ∫ z in J, angularMass n W z := by
    rw [← integral_indicator hJ]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ J
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, angularMass_eq n hs, hSupp z hz, zero_mul]
  rw [he]
  calc
    _ ≤ ∫ _z in J, (6*U) := by
      refine setIntegral_mono_of_nonneg (fun z hz => ?_) (fun z hz => ?_)
        (integrableOn_const (by exact measure_Icc_lt_top.ne))
      · exact mul_nonneg (hW z hz).1 (integral_nonneg fun x => (pulse_nonneg_and_abs_le ..).1)
      · rw [angularMass_eq n hs, slope_tilt_eq z (enlargedShell_sub ha.le ha' hz)]
        have htilt : 0 ≤ 2*((3*z-1)/2) := by linarith only [(enlargedShell_sub ha.le ha' hz).1]
        have htilt' : 2*((3*z-1)/2) ≤ 6*a := by linarith only [hz.2]
        exact (mul_le_mul (hW z hz).2 htilt' htilt (div_nonneg hU ha.le)).trans_eq (by
          field_simp [ha.ne'])
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul]
      change volume.real (Icc (1/3+a/10) (1/3+2*a))*(6*U) ≤ _
      rw [Real.volume_real_Icc_of_le (by linarith only [ha])]
      nlinarith only [mul_nonneg hU ha.le]

theorem angularPairs_bound (n : ℕ) {a U : ℝ} (ha : 0 < a) (ha' : a ≤ 1/32)
    (hU : 0 ≤ U) {W : ℝ → ℝ} (hW : ∀ z ∈ enlargedShell a, 0 ≤ W z ∧ W z ≤ U/a)
    (hSupp : ∀ z ∉ enlargedShell a, W z=0) :
    (∫ z, angularPairs n W z) ≤ (2/3)*(2000000*U*n*a^3) := by
  let J := enlargedShell a
  have hJ : MeasurableSet J := measurableSet_Icc
  have he : (∫ z, angularPairs n W z) = ∫ z in J, angularPairs n W z := by
    rw [← integral_indicator hJ]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ J
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, angularPairs_eq, hSupp z hz, zero_mul]
  rw [he]
  have hid (z : ℝ) (hz : z ∈ J) :
      angularPairs n W z = W z * rareCountFactorial true n ((3*z-1)/2) := by
    have hz' := enlargedShell_sub ha.le ha' hz
    have hp : 0 ≤ (3*z-1)/2 := by linarith [hz'.1]
    have hp' : (3*z-1)/2 ≤ 1/4 := by linarith [hz'.2]
    have hSlope : signedSlope ((3*z-1)/2) = bandSlope z := by
      unfold signedSlope bandSlope
      rw [show 1/2+(3*z-1)/2 = 3*z/2 by ring, show 1-(3*z-1)/2 = 3*(1-z)/2 by ring]
      field_simp [show 1-z ≠ 0 by linarith [hz'.2]]
    rw [angularPairs_eq, rareCountFactorial_eq_actual n hp hp', hSlope]
  rw [setIntegral_congr_fun hJ hid]
  exact rareCount_two_changes_z_weighted n ha ha' hU hW

/-- The weighted moment bound on the enlarged shell with the actual positive
pair count already substituted. -/
theorem angularMoment_enlarged_shell (q l : ℕ) {a U M E : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/32) (hU : 0 ≤ U) (hM : 1 ≤ M) (hE : 0 ≤ E)
    {W : ℝ → ℝ} (hWm : Measurable W)
    (hW : ∀ z ∈ enlargedShell a, 0 ≤ W z ∧ W z ≤ U/a)
    (hSupp : ∀ z ∉ enlargedShell a, W z=0)
    (hshort : ∀ z ∈ enlargedShell a, W z ≠ 0 → ∀ x, Z l (bandSlope z) x ≤ M)
    (hLong : 0 < q → ∀ (j s : ℕ), l ≤ s → ∀ e f h,
      (e = false ∨ h = false) → |normalizedSignedChart W e f h j s| ≤ E) :
    angularMoment (l+q) W ≤
      12*U*a+4000000*M*U*((l+q):ℝ)*a^3+12*(q:ℝ)^2*E := by
  have hf (z : ℝ) : 0 ≤ W z ∧ W z ≤ U/a := by
    by_cases hz : z ∈ enlargedShell a
    · exact hW z hz
    · rw [hSupp z hz]
      exact ⟨le_refl _,div_nonneg hU ha.le⟩
  have hAbs (z : ℝ) : |W z| ≤ U/a := by rw [abs_of_nonneg (hf z).1]; exact (hf z).2
  have hs : ∀ z ∉ Icc (1/3:ℝ) (1/2), W z=0 :=
    fun z hz => hSupp z (fun h => hz (enlargedShell_sub ha.le ha' h))
  have h : angularMoment (l+q) W ≤ _ := angularMoment_le q l hM hE hWm
    (fun z => (hf z).1) hAbs hs
    (fun z _ hz => hshort z (by by_contra hc; exact hz (hSupp z hc)) hz)
    (integrable_angularMass _ hWm hs hAbs) (integrable_angularPairs _ hWm hs hAbs)
    (angularMass_bound _ ha ha' hU hW hSupp) (angularPairs_bound _ ha ha' hU hW hSupp) hLong
  exact h.trans_eq (by push_cast; ring)

end Favard.SignedTripleMain
