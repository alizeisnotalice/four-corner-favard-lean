import Favard.RatioWindow

/-! Geometry of two unit frequency bins in angle-density after (6).
The slope law is the actual finite kernel average. -/

noncomputable section
open Set MeasureTheory Finset
namespace Favard

/-- Positive frequencies in the chosen radial interval and the two unit bins. -/
def angularBinSet (R i j z : ℝ) : Set ℝ :=
  {s | s ∈ Set.Icc R (2*R) ∧ (1-z)*s ∈ Set.Icc i (i+1) ∧ z*s ∈ Set.Icc j (j+1)}

theorem measurableSet_angularBinSet (R i j z : ℝ) : MeasurableSet (angularBinSet R i j z) :=
  measurableSet_Icc.inter ((measurableSet_Icc.preimage (measurable_const.mul measurable_id)).inter
    (measurableSet_Icc.preimage (measurable_const.mul measurable_id)))

theorem angularBinSet_subset (R i j z : ℝ) : angularBinSet R i j z ⊆ Set.Icc (i+j) (i+j+2) := by
  rintro s ⟨_,h₁,h₂⟩
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

private theorem angularBin_angle_gap {q : ℕ} {R i j z z₀ s s₀ : ℝ} (hR : (4:ℝ)^q ≤ R)
    (hz₀ : z₀ ∈ Set.Icc 0 1) (hs : s ∈ angularBinSet R i j z)
    (hs₀ : s₀ ∈ angularBinSet R i j z₀) :
    z - z₀ ≤ 3*kernelScale q := by
  have hspos := (show (0:ℝ)<4^q by positivity).trans_le (hR.trans hs.1.1)
  have hfreq := angularBinSet_subset R i j z hs
  have hfreq₀ := angularBinSet_subset R i j z₀ hs₀
  have hz := mul_le_mul_of_nonneg_left (show s₀-s ≤ 2 by linarith [hfreq.1,hfreq₀.2]) hz₀.1
  have hdiff : (z-z₀)*s ≤ 3 := by linarith [hs.2.2.2,hs₀.2.2.1,hz₀.2]
  have hscale : kernelScale q * (4:ℝ)^q = 1 := by
    rw [kernelScale, div_pow, one_pow, div_mul_cancel₀ _ (by positivity)]
  have hscaled := mul_le_mul_of_nonneg_left (hR.trans hs.1.1) (kernelScale_pos q).le
  rw [hscale] at hscaled
  apply (mul_le_mul_iff_left₀ hspos).mp
  linarith only [hdiff, hscaled]

/-- The full set of possible normalized slopes lies in a single interval of
width 6 times the coarse scale. Its location is independent of the words. -/
theorem angularBin_angle_window (q : ℕ) {R : ℝ} (hR : (4:ℝ)^q ≤ R) (i j : ℝ) :
    ∃ x : ℝ, ∀ z ∈ Set.Icc (0:ℝ) 1, (angularBinSet R i j z).Nonempty →
      z ∈ Set.Icc x (x+6*kernelScale q) := by
  by_cases h : ∃ z ∈ Set.Icc (0:ℝ) 1, (angularBinSet R i j z).Nonempty
  · obtain ⟨z₀,hz₀,s₀,hs₀⟩ := h
    refine ⟨z₀-3*kernelScale q, ?_⟩
    rintro z hz ⟨s,hs⟩
    constructor <;> linarith only [angularBin_angle_gap hR hz₀ hs hs₀,
      angularBin_angle_gap hR hz hs₀ hs]
  · exact ⟨0, fun z hz hs => (h ⟨z,hz,hs⟩).elim⟩

private theorem binLength_le_two (R i j z : ℝ) : volume.real (angularBinSet R i j z) ≤ 2 := by
  have h := measureReal_mono (μ := volume) (angularBinSet_subset R i j z) measure_Icc_lt_top.ne
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  linarith

private theorem kernelRatio_in_unit {m : ℕ} (u v : DifferenceWord m) :
    kernelA u / (kernelA u + kernelB v) ∈ Set.Icc (0:ℝ) 1 := by
  have ha := kernelA_mem_Icc u
  have hb := kernelB_mem_Icc v
  have hk := kernelScale_pos m
  have hs : 0 < kernelA u + kernelB v := by linarith [ha.1,hb.1]
  exact ⟨div_nonneg (by linarith [ha.1]) hs.le,
    (div_le_one hs).mpr (by linarith [hb.1])⟩

private theorem kernelAverage_le_words {m : ℕ} {f g : ℝ → ℝ → ℝ}
    (h : ∀ u v : DifferenceWord m, f (kernelA u) (kernelB v) ≤ g (kernelA u) (kernelB v)) :
    kernelAverage m f ≤ kernelAverage m g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => h u v) (sq_nonneg _)

private theorem kernelAverage_mul_left (m : ℕ) (c : ℝ) (f : ℝ → ℝ → ℝ) :
    kernelAverage m (fun A B => c*f A B) = c*kernelAverage m f := by
  unfold kernelAverage
  simp_rw [← mul_sum]
  ring

/-- Joint ds dη_m mass of the two frequency bins at scale R. The auxiliary
q may be any depth at most m such that 4^q ≤ R. -/
theorem angularBin_mass {q m : ℕ} (hm : q ≤ m) {R : ℝ} (hR : (4:ℝ)^q ≤ R) (i j : ℝ) :
    kernelAverage m (fun A B => volume.real (angularBinSet R i j (A/(A+B)))) ≤
      784*(3/8:ℝ)^q := by
  obtain ⟨x,hx⟩ := angularBin_angle_window q hR i j
  let f (A B : ℝ) : ℝ := if A/(A+B) ∈ Set.Icc x (x+6*kernelScale q) then 1 else 0
  have hbound : kernelAverage m (fun A B => volume.real (angularBinSet R i j (A/(A+B)))) ≤
      2 * kernelAverage m f := by
    rw [← kernelAverage_mul_left]
    apply kernelAverage_le_words
    intro u v
    dsimp only [f]
    split
    · simpa using binLength_le_two R i j ((kernelA u)/(kernelA u+kernelB v))
    · rename_i h
      have he : angularBinSet R i j ((kernelA u)/(kernelA u+kernelB v)) = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        exact fun hn => h (hx _ (kernelRatio_in_unit u v) hn)
      simp [he]
  have hf : kernelAverage m f ≤ 56*(6*kernelScale q+kernelScale m)^differenceExponent :=
    kernelAverage_ratio_interval m x (6*kernelScale q) (by have := kernelScale_pos q; positivity)
  have hscale : kernelScale m ≤ kernelScale q := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hbase : 6*kernelScale q+kernelScale m ≤ 7*kernelScale q := by linarith only [hscale]
  have hmono := Real.rpow_le_rpow (show 0 ≤ 6*kernelScale q+kernelScale m by
    have := kernelScale_pos m; have := kernelScale_pos q; positivity) hbase differenceExponent_pos.le
  rw [Real.mul_rpow (by norm_num) (kernelScale_pos q).le, kernelScale_rpow_exponent] at hmono
  have hd : differenceExponent ≤ 1 := (div_le_one (Real.log_pos (by norm_num))).mpr
    (Real.log_le_log (by norm_num) (by norm_num))
  have hseven : (7:ℝ)^differenceExponent ≤ 7 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤7) hd
  linarith only [hbound,hf,hmono,mul_le_mul_of_nonneg_right hseven (show 0 ≤ (3/8:ℝ)^q by positivity)]

/-- A bounded integrand on the bins can be paid for by its local upper bound
times the same joint mass estimate. -/
theorem angularBin_weighted {q m : ℕ} (hm : q ≤ m) {R : ℝ} (hR : (4:ℝ)^q ≤ R)
    (i j : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hint : ∀ u v : DifferenceWord m, IntegrableOn (F (kernelA u) (kernelB v))
      (angularBinSet R i j (kernelA u/(kernelA u+kernelB v))))
    (hle : ∀ u v : DifferenceWord m, ∀ s ∈ angularBinSet R i j (kernelA u/(kernelA u+kernelB v)),
      F (kernelA u) (kernelB v) s ≤ M) :
    kernelAverage m (fun A B => ∫ s in angularBinSet R i j (A/(A+B)), F A B s) ≤
      M*(784*(3/8:ℝ)^q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (angularBin_mass hm hR i j) hM)
  rw [← kernelAverage_mul_left]
  apply kernelAverage_le_words
  intro u v
  let z := kernelA u/(kernelA u+kernelB v)
  have hfin : volume (angularBinSet R i j z) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (angularBinSet_subset R i j z)) measure_Icc_lt_top).ne
  have h := setIntegral_mono_on (hint u v) (integrableOn_const (C := M) hfin)
    (measurableSet_angularBinSet R i j z) (hle u v)
  simpa only [setIntegral_const, smul_eq_mul, mul_comm M] using h

end Favard
