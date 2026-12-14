import Favard.TriplePatternsIntegral
import Favard.RateMajorant

/-! The repeated-address term in the disjoint cubic expansion has linear integrated
cost, uniformly over measurable compact slope subsets. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.TriplePatterns

theorem repeated_words_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (J : Set ℝ), MeasurableSet J →
      J ⊆ Ioc (1/2:ℝ) 1 →
      (∫ t in J, |(∫ x, Z n t x^3) -
        12*∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m, ∫ x, chart (m-1-s) s t x|) ≤
        C*((n:ℝ)+1) := by
  obtain ⟨K,hK,hE,_⟩ := angular_short_energy_budget
  refine ⟨3*K,by positivity,?_⟩
  intro n J hJ hsub
  have he : IntegrableOn (energy n) (Ioc (1/2:ℝ) 1) := ((continuousOn_energy n).intervalIntegrable_of_Icc (by norm_num)).1
  have hc : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Ioc (1/2:ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hi : IntegrableOn (fun t => 3*energy n t-2) (Ioc (1/2:ℝ) 1) := (he.const_mul 3).sub hc
  have eqJ (t : ℝ) (ht : t ∈ J) :
      |(∫ x, Z n t x^3) - 12*∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m,
        ∫ x, chart (m-1-s) s t x| = 3*energy n t-2 := by
    have hl := hsub ht
    rw [cubic_by_split n hl.1.le hl.2,add_sub_cancel_right,abs_of_nonneg (by linarith [energy_ge_one n t])]
  rw [setIntegral_congr_fun hJ eqJ]
  calc
    _ ≤ ∫ t in Ioc (1/2:ℝ) 1, 3*energy n t-2 := setIntegral_mono_set hi
      (Eventually.of_forall fun t => by change 0 ≤ 3*energy n t-2; linarith [energy_ge_one n t]) (Eventually.of_forall hsub)
    _ ≤ ∫ t in Ioc (1/2:ℝ) 1, 3*energy n t := integral_mono hi (he.const_mul _)
      (fun _ => by linarith)
    _ = 3*∫ t in Ioc (1/2:ℝ) 1, energy n t := integral_const_mul ..
    _ ≤ _ := by linarith [hE n]

private theorem scaled_energy_integral (n : ℕ) :
    IntegrableOn (fun z => energy n (bandSlope z)) (Icc (1/3:ℝ) (1/2)) ∧
    (∫ z in Icc (1/3:ℝ) (1/2), energy n (bandSlope z)) ≤
      ∫ t in Ioc (1/2:ℝ) 1, energy n t := by
  let d (z : ℝ) := 1/(1-z)^2
  have hu : uIcc (1/3:ℝ) (1/2) = Icc (1/3:ℝ) (1/2) := uIcc_of_le (by norm_num)
  have hp {z : ℝ} (hz : z ∈ uIcc (1/3:ℝ) (1/2)) : 0 < 1-z := by
    rw [hu] at hz; linarith [hz.2]
  have hd (z : ℝ) (hz : z ∈ uIcc (1/3:ℝ) (1/2)) : HasDerivAt bandSlope (d z) z := by
    have h := (hasDerivAt_id z).div ((hasDerivAt_id z).const_sub 1) (hp hz).ne'
    convert! h using 1
    dsimp [d]
    ring
  have hc : ContinuousOn d (uIcc (1/3:ℝ) (1/2)) :=
    continuousOn_const.div ((continuous_const.sub continuous_id).pow 2).continuousOn
      (fun z hz => pow_ne_zero 2 (hp hz).ne')
  have hsub : MapsTo bandSlope (uIcc (1/3:ℝ) (1/2)) (Icc (1/2:ℝ) 1) := by
    intro z hz
    rw [hu] at hz
    exact ⟨(slope_facts hz).1,(slope_facts hz).2.1⟩
  have hE := (continuousOn_energy n).comp (fun z hz => (hd z hz).continuousAt.continuousWithinAt) hsub
  have hIE : IntervalIntegrable (fun z => energy n (bandSlope z)) volume (1/3) (1/2) :=
    hE.intervalIntegrable
  refine ⟨(integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hIE.1,?_⟩
  have hchange := intervalIntegral.integral_comp_mul_deriv' hd hc
    ((continuousOn_energy n).mono hsub.image_subset)
  have e₁ : bandSlope (1/3)=1/2 := by norm_num [bandSlope]
  have e₂ : bandSlope (1/2)=1 := by norm_num [bandSlope]
  rw [e₁,e₂] at hchange
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (1/3:ℝ) ≤ 1/2),
    ← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1),← hchange]
  apply intervalIntegral.integral_mono_on (by norm_num) hIE ((hE.mul hc).intervalIntegrable)
  intro z hz
  have h1 : 0 < 1-z := by linarith [hz.2]
  have h2 : 1 ≤ d z := (le_div_iff₀ (sq_pos_of_pos h1)).2
    (by nlinarith [hz.1,hz.2,mul_nonneg (show 0 ≤ z by linarith [hz.1]) (show 0 ≤ 1-z by linarith [hz.2])])
  exact le_mul_of_one_le_right (by linarith [energy_ge_one n (bandSlope z)]) h2

/-- For every measurable subset of the entire closed z band, the exact unsigned
cubic differs from the twelve normalized residual charts by a nonnegative
quantity at most C(n+1), uniformly in both the set and the depth. -/
theorem cubic_angular_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (J : Set ℝ), MeasurableSet J →
      J ⊆ Icc (1/3:ℝ) (1/2) →
      let E := (∫ z in J, ∫ x, Z n (bandSlope z) x^3)-
        12*∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m, normalizedChart J (m-1-s) s
      E = ∫ z in J, 3*energy n (bandSlope z)-2 ∧ E ∈ Icc 0 (C*((n:ℝ)+1)) := by
  obtain ⟨K,hK,hbudget,_⟩ := angular_short_energy_budget
  refine ⟨3*K,by positivity,?_⟩
  intro n J hJ hsub
  obtain ⟨hI,hB⟩ := scaled_energy_integral n
  have hc : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Icc (1/3:ℝ) (1/2)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hR : IntegrableOn (fun z => 3*energy n (bandSlope z)-2) (Icc (1/3:ℝ) (1/2)) :=
    (hI.const_mul 3).sub hc
  have hD : IntegrableOn (fun z => 12*∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m,
    ∫ x, chart (m-1-s) s (bandSlope z) x) J :=
    (integrable_finsetSum _ (fun m _ => integrable_finsetSum _
      (fun s _ => (chart_integral_on (m-1-s) s hJ hsub).1))).const_mul 12
  have hi : IntegrableOn (fun z => ∫ x, Z n (bandSlope z) x^3) J := by
    apply ((hR.mono_set hsub).add hD).congr_fun _ hJ
    intro z hz
    have ht := slope_facts (hsub hz)
    exact (cubic_by_split n ht.1 ht.2.1).symm
  have h := cubic_integral_by_patterns n hJ hsub
  rw [integral_sub hi (hR.mono_set hsub)] at h
  dsimp only
  have he : (∫ z in J, ∫ x, Z n (bandSlope z) x^3)-
      12*∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m, normalizedChart J (m-1-s) s =
      ∫ z in J, 3*energy n (bandSlope z)-2 := by linarith only [h]
  rw [he]
  refine ⟨rfl,integral_nonneg (fun z => by change 0 ≤ 3*energy n (bandSlope z)-2; linarith [energy_ge_one n (bandSlope z)]),?_⟩
  calc
    _ ≤ ∫ z in Icc (1/3:ℝ) (1/2), 3*energy n (bandSlope z)-2 :=
      setIntegral_mono_set hR (Eventually.of_forall fun z => by
        change 0 ≤ 3*energy n (bandSlope z)-2; linarith [energy_ge_one n (bandSlope z)])
        (Eventually.of_forall hsub)
    _ ≤ ∫ z in Icc (1/3:ℝ) (1/2), 3*energy n (bandSlope z) :=
      integral_mono hR (hI.const_mul 3) (fun _ => by linarith)
    _ = 3*∫ z in Icc (1/3:ℝ) (1/2), energy n (bandSlope z) := integral_const_mul ..
    _ ≤ _ := by linarith [hbudget n]

end Favard.TriplePatterns
