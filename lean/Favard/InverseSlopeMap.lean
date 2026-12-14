import Favard.RateSlope

/-! On compact subintervals of the basic band, transfer integrals of continuous
weights between the original slope and its normalized coordinate. -/

noncomputable section
open MeasureTheory Set
namespace Favard

theorem compact_slope_strictMono : StrictMonoOn (fun t : ℝ => t/(1+t)) (Ici (0:ℝ)) := by
  intro a ha b hb h
  rw [div_lt_div_iff₀ (by linarith [mem_Ici.mp ha]) (by linarith [mem_Ici.mp hb])]
  linarith

theorem compact_slope_image_mem {a b t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a b) :
    t/(1+t) ∈ Icc (a/(1+a)) (b/(1+b)) :=
  ⟨compact_slope_strictMono.monotoneOn ha (ha.trans ht.1) ht.1,
    compact_slope_strictMono.monotoneOn (ha.trans ht.1) ((ha.trans ht.1).trans ht.2) ht.2⟩

theorem compact_slope_endpoints {a b : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1) :
    1/3 < a/(1+a) ∧ a/(1+a) < b/(1+b) ∧ b/(1+b) ≤ 1/2 := by
  have ha' : 0 ≤ a := by linarith
  have hb' := ha'.trans hab.le
  exact ⟨by rw [lt_div_iff₀ (by linarith)]; linarith,
    compact_slope_strictMono ha' hb' hab, by rw [div_le_iff₀ (by linarith)]; linarith⟩

/-- Exact change of variables with Jacobian `1/(1+t)^2`, plus the two
bounds used for transferring a weighted inequality in normalized coordinates. -/
theorem compact_slope_integral_jacobian {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (a/(1+a)) (b/(1+b)))) :
    (∫ t in Icc a b, g (t/(1+t)) * (1/(1+t)^2)) =
      (∫ z in Icc (a/(1+a)) (b/(1+b)), g z) := by
  let f (t : ℝ) := t/(1+t)
  let d (t : ℝ) := 1/(1+t)^2
  have ha' : 0 ≤ a := by linarith
  have hab' : f a ≤ f b := compact_slope_strictMono.monotoneOn ha' (ha'.trans hab) hab
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < 1+t := by
    rw [uIcc_of_le hab] at ht
    linarith [ht.1]
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt f (d t) t := by
    have h := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) (hp t ht).ne'
    convert! h using 1
    dsimp [d]
    ring
  have hc : ContinuousOn d (uIcc a b) := continuousOn_const.div
    ((continuous_const.add continuous_id).pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hp t ht).ne')
  have hf : ContinuousOn g (f '' uIcc a b) := hg.mono (by
    rintro z ⟨t,ht,rfl⟩
    exact compact_slope_image_mem ha' (uIcc_of_le hab ▸ ht))
  have h := intervalIntegral.integral_comp_mul_deriv' hd hc hf
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab',
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  exact h

theorem compact_slope_integral_compare {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (a/(1+a)) (b/(1+b))))
    (hn : ∀ z ∈ Icc (a/(1+a)) (b/(1+b)), 0 ≤ g z) :
    (∫ z in Icc (a/(1+a)) (b/(1+b)), g z) ≤ (∫ t in Icc a b, g (t/(1+t))) ∧
    (∫ t in Icc a b, g (t/(1+t))) ≤ 4*(∫ z in Icc (a/(1+a)) (b/(1+b)), g z) := by
  let f (t : ℝ) := t/(1+t)
  let d (t : ℝ) := 1/(1+t)^2
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < 1+t := by linarith [ht.1]
  have hf : ContinuousOn f (Icc a b) := continuousOn_id.div (continuous_const.add continuous_id).continuousOn
    (fun t ht => (hp t ht).ne')
  have hd : ContinuousOn d (Icc a b) := continuousOn_const.div
    ((continuous_const.add continuous_id).pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hp t ht).ne')
  have hgf := hg.comp hf (fun _ ht => compact_slope_image_mem (by linarith) ht)
  have hJ := compact_slope_integral_jacobian ha hab hb hg
  rw [← hJ]
  have hI := hgf.integrableOn_compact isCompact_Icc (μ := volume)
  have hD := (hgf.mul hd).integrableOn_compact isCompact_Icc (μ := volume)
  have hbd (t : ℝ) (ht : t ∈ Icc a b) : 1/4 ≤ d t ∧ d t ≤ 1 := by
    have hpos := sq_pos_of_pos (hp t ht)
    have ht' := ha.trans ht.1
    have ht'' := ht.2.trans hb
    dsimp [d]
    constructor
    · rw [le_div_iff₀ hpos]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht'') (by linarith : 0 ≤ 3+t)]
    · rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg t]
  constructor
  · apply setIntegral_mono_on hD hI measurableSet_Icc
    intro t ht
    exact mul_le_of_le_one_right (hn _ (compact_slope_image_mem (by linarith) ht)) (hbd t ht).2
  · rw [← integral_const_mul]
    apply setIntegral_mono_on hI (hD.const_mul _) measurableSet_Icc
    intro t ht
    have hpos := hn _ (compact_slope_image_mem (by linarith) ht)
    change g (t/(1+t)) ≤ 4*(g (t/(1+t))*d t)
    linarith only [mul_le_mul_of_nonneg_left (hbd t ht).1 hpos]

end Favard
