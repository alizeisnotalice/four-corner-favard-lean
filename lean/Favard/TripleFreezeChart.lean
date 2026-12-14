import Favard.TripleFreezeFinite
import Favard.ExteriorChartsInitial

/-! Finite-to-infinite stopping comparison for the exterior argument. The angle in G
is always the original angle of an actual nonzero finite test. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.TripleFreeze
open TripleGeometry TriplePatterns

def square := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def digitCost {j s : ℕ} (G : Set ℝ) (w : Pattern j s) :=
  (S (kernelScale (j+1)) (digitAxis w.1) (digitAxis w.2))⁻¹ *
    ∫ v in square, residualTest w (bandTest G) v

def Viable {j s : ℕ} (G : Set ℝ) (w : Pattern j s) : Prop :=
  ∃ v ∈ square, residualTest w (bandTest G) v ≠ 0

theorem digitCost_bounds {j s : ℕ} (G : Set ℝ) (w : Pattern j s) : digitCost G w ∈ Icc 0 (1/4) := by
  obtain ⟨hs,_⟩ := (parameter_bounds (scale_bounds j).1 (scale_bounds j).2
    (digitAxis_admissible w.1) (digitAxis_admissible w.2)).1
  have hS : 0 < S (kernelScale (j+1)) (digitAxis w.1) (digitAxis w.2) := by linarith
  have hI : (∫ v in square, residualTest w (bandTest G) v) ≤ 1 := by
    calc
      _ ≤ ∫ _v in square, (1:ℝ) := integral_mono_of_nonneg
        (Eventually.of_forall fun v => (residualTest_band_bounds w G v).1)
        (integrableOn_const ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
        (Eventually.of_forall fun v => (residualTest_band_bounds w G v).2)
      _ = 1 := by
        rw [setIntegral_const,smul_eq_mul,mul_one,square,Measure.volume_eq_prod,measureReal_prod_prod]
        norm_num [Real.volume_real_Icc]
  refine ⟨mul_nonneg (inv_nonneg.mpr hS.le) (integral_nonneg fun v => (residualTest_band_bounds w G v).1),?_⟩
  exact (mul_le_of_le_one_right (inv_nonneg.mpr hS.le) hI).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hs)

theorem digitCost_zero {j s : ℕ} {G : Set ℝ} {w : Pattern j s} (h : ¬Viable G w) :
    digitCost G w=0 := by
  have hz : ∀ v ∈ square, residualTest w (bandTest G) v=0 := by
    intro v hv
    by_contra hn
    exact h ⟨v,hv,hn⟩
  unfold digitCost
  have hsq : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  rw [setIntegral_congr_fun hsq (g := fun _ => (0:ℝ)) hz]
  simp

private theorem nonzero_test {G : Set ℝ} {z a b c : ℝ} (h : bandTest G (z,a,b,c) ≠ 0) :
    z ∈ G ∧ b ∈ Icc (0:ℝ) 1 := by
  constructor
  · by_contra hz
    exact h (by simp [bandTest,hz])
  · by_contra hb
    have hi : indicatorTest (z,a,b,c)=0 := by
      change _*((Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) b)*_=0
      rw [Set.indicator_of_notMem hb]
      ring
    exact h (by simp only [bandTest,hi,mul_zero])

/-- Every viable finite chart keeps every extension in the large plateau, with an
explicit point of the original angular set witnessing activity. -/
theorem viable_continuations {G : Set ℝ} {j s : ℕ} {ω : Omega}
    (h : Viable G (realization j s ω)) (C : ℝ) (hC : 3 ≤ C) :
    ω ∈ Active G C j s ∧ |height j ω| ≤ 23*kernelScale s := by
  obtain ⟨v,hv,hn⟩ := h
  let w := realization j s ω
  let g := kernelScale (j+1)
  let q := kernelScale s
  let X := digitAxis w.1
  let Y := digitAxis w.2
  let z := angle g q X Y v
  have hq : 0 < q := kernelScale_pos s
  obtain ⟨hz,hm⟩ := nonzero_test hn
  change z ∈ G at hz
  have hheight := collision_height (scale_bounds j).1 (scale_bounds j).2 hq
    (digitAxis_admissible w.1) (digitAxis_admissible w.2) hv hm
  have hs : 4 ≤ S g X Y := (parameter_bounds (scale_bounds j).1 (scale_bounds j).2
    (digitAxis_admissible w.1) (digitAxis_admissible w.2)).1.1
  have hs0 : 0 < S g X Y := by linarith
  have hpos : 0 < angleScale g q X Y := div_pos (mul_pos (kernelScale_pos _) hq) hs0
  have hscale : angleScale g q X Y ≤ q := by
    apply (div_le_iff₀ hs0).2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (scale_bounds j).2 (by linarith)) hq.le
  have hu : |v.2-v.1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hv.1.1,hv.1.2,hv.2.1,hv.2.2]
  have hang : |zZero g X Y-z| ≤ q := by
    rw [abs_sub_comm]
    dsimp [z,angle]
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hpos]
    exact (mul_le_of_le_one_right hpos.le hu).trans hscale
  obtain ⟨hH,hZ⟩ := finite_infinite_closeness j s ω
  change |height j ω-H g X Y| ≤ 22*q at hH
  change |center j ω-zZero g X Y| ≤ 2*q at hZ
  have hh : |center j ω-z| ≤ 3*q := (abs_sub_le _ (zZero g X Y) _).trans (by linarith)
  have hqs : q ≤ kernelScale (reveal s) := scale_antitone (by unfold reveal; omega)
  refine ⟨⟨ω,rfl,z,hz,hh.trans (mul_le_mul hC hqs hq.le (by linarith))⟩,?_⟩
  have hh' := abs_sub_le (height j ω) (H g X Y) 0
  simp only [sub_zero] at hh'
  linarith only [hh',hH,hheight]

def mollified (φ : ℝ → ℝ) (s : ℕ) (h : ℝ) := (kernelScale s)⁻¹*φ (h/kernelScale s)

def smoothingCost (G : Set ℝ) (C : ℝ) (φ : ℝ → ℝ) (j s : ℕ) :=
  ∫ ω, (Active G C j s).indicator (fun η => mollified φ s (height j η)) ω ∂law

private theorem integrable_digitCost (G : Set ℝ) (j s : ℕ) :
    Integrable (fun ω => digitCost G (realization j s ω)) law := by
  let F := fun u : Snapshot j s (j+1+s) => digitCost G (snapshotEquiv j s u)
  have hM : Measurable (fun ω => F (snapshot j s (j+1+s) ω)) :=
    (measurable_of_countable F).comp (measurable_snapshot j s (j+1+s))
  have hM' : Measurable (fun ω => digitCost G (realization j s ω)) := by
    simpa only [F,realization_eq] using hM
  refine Integrable.of_bound hM'.aestronglyMeasurable (1/4) (Eventually.of_forall fun ω => ?_)
  have h := digitCost_bounds G (realization j s ω)
  change ‖digitCost G (realization j s ω)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem integrable_active_mollified (G : Set ℝ) (C : ℝ) {M : ℝ} (φ : ℝ → ℝ)
    (hm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc 0 M) (j a s : ℕ) :
    Integrable ((Active G C j a).indicator (fun η => mollified φ s (height j η))) law := by
  apply Integrable.indicator _ (active_measurable G C j a)
  apply Integrable.of_bound (C := (kernelScale s)⁻¹*M)
  · exact ((hm.comp ((measurable_center_height j).2.div_const (kernelScale s))).const_mul
      (kernelScale s)⁻¹).aestronglyMeasurable
  · filter_upwards with ω
    change ‖(kernelScale s)⁻¹*φ (height j ω/kernelScale s)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (kernelScale_pos s).le) (hφ _).1)]
    exact mul_le_mul_of_nonneg_left (hφ _).2 (inv_nonneg.mpr (kernelScale_pos s).le)

set_option maxHeartbeats 1000000 in
theorem normalizedChart_le_smoothingCost {G : Set ℝ} {C M : ℝ} (hC : 3 ≤ C) (φ : ℝ → ℝ)
    (hm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc 0 M)
    (hplateau : ∀ x, |x| ≤ 23 → 1 ≤ φ x) (j s : ℕ) :
    normalizedChart G j s ≤ smoothingCost G C φ j s/64 := by
  let f (ω : Omega) := digitCost G (realization j s ω)
  let Q := (kernelScale s)⁻¹
  have hq : 0 < kernelScale s := kernelScale_pos s
  have hQ : 0 < Q := inv_pos.mpr hq
  have hf : Integrable f law := integrable_digitCost G j s
  let W := (Active G C j s).indicator (fun η => mollified φ s (height j η))
  have hw : Integrable W law := integrable_active_mollified G C φ hm hφ j s s
  have hpoint (ω : Omega) : 4*Q*f ω ≤ W ω := by
    by_cases hv : Viable G (realization j s ω)
    · obtain ⟨ha,hb⟩ := viable_continuations hv C hC
      have hh := hplateau (height j ω/kernelScale s)
        (by rw [abs_div,abs_of_pos hq]; exact (div_le_iff₀ hq).2 hb)
      change _ ≤ (Active G C j s).indicator _ ω
      rw [Set.indicator_of_mem ha]
      change _ ≤ Q*φ _
      have h4 : 4*f ω ≤ 1 := by
        have hh0 : f ω ≤ 1/4 := (digitCost_bounds G (realization j s ω)).2
        linarith only [hh0]
      calc
        _ = Q*(4*f ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans hh) hQ.le
    · have he : f ω=0 := digitCost_zero hv
      rw [he,mul_zero]
      by_cases ha : ω ∈ Active G C j s
      · change 0 ≤ (Active G C j s).indicator _ ω
        rw [Set.indicator_of_mem ha]
        exact mul_nonneg hQ.le (hφ _).1
      · simp [W,ha]
  have hi := integral_mono (hf.const_mul (4*Q)) hw hpoint
  rw [integral_const_mul] at hi
  change _ ≤ (∫ ω, W ω ∂law)/64
  unfold normalizedChart
  change (1/(16*kernelScale s))*((Fintype.card (Pattern j s):ℝ)⁻¹*∑ w : Pattern j s, digitCost G w) ≤ _
  rw [← integral_realization j s (digitCost G)]
  change (1/(16*kernelScale s))*(∫ ω, f ω ∂law) ≤ _
  rw [show 1/(16*kernelScale s)=Q/16 by dsimp [Q]; ring]
  linarith only [hi]

end Favard.TripleFreeze
