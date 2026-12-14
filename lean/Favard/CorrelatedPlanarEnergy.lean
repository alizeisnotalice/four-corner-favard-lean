import Favard.CorrelatedPlanarConeEnergy
import Favard.CorrelatedPlanarShell
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Set Finset
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false

private theorem orient_continuous (neg : Bool) : Continuous (orient neg) := by
  cases neg
  · exact continuous_id
  · exact continuous_neg

private theorem oriented_energy_continuous (e : Bool) (p : Law) (n : ℕ) (neg : Bool) :
    Continuous (Function.uncurry (fun z s => frequencyEnergy e p n z (orient neg s))) := by
  have hm : Continuous (fun w : ℝ × ℝ => (w.1,orient neg w.2)) :=
    continuous_fst.prodMk ((orient_continuous neg).comp continuous_snd)
  have h := (continuous_frequencyEnergy e p n).comp hm
  exact h

private theorem shell_bound {p : Law} (hp : Probability p) {c : ℝ} (hc : (1/9:ℝ) ≤ c)
    (hcoll : ∀ j, collision p j = c^j) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (e neg : Bool) (n q : ℕ) :
    (∫ z in a..b, ∫ s in ((4:ℝ)^q)..((4:ℝ)^(q+1)), frequencyEnergy e p n z (orient neg s)) ≤
      (1728*gainConstant^2*coneConstant)*shellWeight e c n q := by
  let R := (4:ℝ)^q
  let T := (4:ℝ)^n
  let r := if q ≤ n then 4*(R/T) else (T/R)^2
  let j := min q n
  let K := 12*gainConstant^2*coneConstant
  have hK := coneConstant_pos.le
  let E (z s : ℝ) := frequencyEnergy e p n z (orient neg s)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hr : 0 ≤ r := by dsimp [r]; split <;> positivity
  have hj : (4:ℝ)^j ≤ R := pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
  have hweight (s : ℝ) (hs : s ∈ Icc R (4*R)) (z : ℝ) (hz : z ∈ Icc a b) :
      ‖multiplier p n z (orient neg s)‖ ≤ gainConstant*r ∧
      ‖multiplierGrad p n z (orient neg s)‖ ≤ gainConstant*max 1 |orient neg s| * r := by
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨ha.trans hz.1,hz.2.trans hb⟩
    have hs₀ : 0 < s := hR₀.trans_le hs.1
    have hscale : |invScale n * orient neg s| = s/T := by
      rw [abs_mul,abs_of_pos (invScale_pos n),invScale_eq]
      cases neg <;> simp [orient,abs_of_pos hs₀,T,div_eq_mul_inv,mul_comm]
    by_cases hq : q ≤ n
    · have hbound : |invScale n * orient neg s| ≤ r := by
        rw [hscale,show r = 4*(R/T) by simp [r,hq],← mul_div_assoc]
        exact div_le_div_of_nonneg_right hs.2 hT.le
      exact ⟨(multiplier_low hp n hz' _).trans (mul_le_mul_of_nonneg_left hbound gainConstant_pos.le),
        (multiplierGrad_low hp n z _).trans (mul_le_mul_of_nonneg_left hbound
          (mul_nonneg gainConstant_pos.le ((abs_nonneg _).trans (le_max_right _ _))))⟩
    · have hs' : orient neg s ≠ 0 := by cases neg <;> simpa [orient] using hs₀.ne'
      have hbound : |invScale n * orient neg s|⁻¹ ^ 2 ≤ r := by
        rw [hscale,inv_div,show r = (T/R)^2 by simp [r,hq]]
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hT.le hR₀ hs.1) _
      exact ⟨(multiplier_high hp n z hs').trans (mul_le_mul_of_nonneg_left hbound gainConstant_pos.le),
        (multiplierGrad_high hp n z hs').trans (mul_le_mul_of_nonneg_left hbound
          (mul_nonneg gainConstant_pos.le ((abs_nonneg _).trans (le_max_right _ _))))⟩
  have h1 := energy_cone_weighted hp (min_le_right q n) ha hab hb hR
    (hj.trans (by linarith : R ≤ 4*R)) hr neg e
    (fun s hs z hz => hweight s ⟨hs.1,by linarith [hs.2]⟩ z hz)
  have h2 := energy_cone_weighted hp (min_le_right q n) ha hab hb
    (by linarith : 1 ≤ 2*R) (hj.trans (by linarith : R ≤ 4*(2*R))) hr neg e
    (fun s hs z hz => hweight s ⟨by linarith [hs.1],by linarith [hs.2]⟩ z hz)
  have hsplit (z : ℝ) : (∫ s in R..4*R, E z s) =
      (∫ s in R..2*R, E z s) + (∫ s in 2*R..2*(2*R), E z s) := by
    have hc' : Continuous (E z) := by
      have hm : Continuous (fun s : ℝ => (z,s)) := continuous_const.prodMk continuous_id
      have hh := (oriented_energy_continuous e p n neg).comp hm
      exact hh
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hc'.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
    rw [show 2*(2*R) = 4*R by ring]
  have hi (r s : ℝ) : IntervalIntegrable (fun z => ∫ x in r..s, E z x) volume a b :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (oriented_energy_continuous e p n neg) r s).intervalIntegrable _ _
  have hsum : (∫ z in a..b, ∫ s in R..4*R, E z s) ≤
      (9*K)*R^(1+freqOrder e)*c^j*r^2 := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (hi _ _) (hi _ _)]
    rw [hcoll] at h1 h2
    have h2' : K*(2*R)^(1+freqOrder e)*r^2*c^j ≤ 8*K*R^(1+freqOrder e)*r^2*c^j := by
      have hc₀ : 0 ≤ c := by linarith
      cases e <;> norm_num [freqOrder,mul_pow]
      · nlinarith only [show 0 ≤ K*R*r^2*c^j by dsimp [K]; positivity]
      · ring_nf; exact le_rfl
    have h1' : (∫ z in a..b, ∫ s in R..2*R, E z s) ≤ K*R^(1+freqOrder e)*r^2*c^j := h1
    have h2'' : (∫ z in a..b, ∫ s in 2*R..2*(2*R), E z s) ≤ K*(2*R)^(1+freqOrder e)*r^2*c^j := h2
    linarith only [h1',h2'',h2']
  rw [pow_succ']
  change (∫ z in a..b, ∫ s in R..4*R, E z s) ≤ _
  refine hsum.trans ?_
  by_cases hq : q ≤ n
  · have h := shell_low_le e hc hq
    have he : r^2 = 16*(R/T)^2 := by
      change (if q ≤ n then 4*(R/T) else (T/R)^2)^2 = _
      rw [if_pos hq,mul_pow]
      norm_num
    rw [he,show j = q by exact min_eq_left hq]
    dsimp [K]
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ 1728*gainConstant^2*coneConstant by positivity)
    linarith only [h']
  · have hc₀ : 0 ≤ c := by linarith
    have h := shell_high_le e hc₀ (lt_of_not_ge hq)
    have he : r^2 = (T/R)^4 := by
      change (if q ≤ n then 4*(R/T) else (T/R)^2)^2 = _
      rw [if_neg hq,← pow_mul]
    rw [he,show j = n by exact min_eq_right (Nat.le_of_lt (lt_of_not_ge hq))]
    dsimp [K]
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ 1728*gainConstant^2*coneConstant by positivity)
    have hW := shellWeight_nonneg e hc₀ n q
    have h'' := mul_le_mul_of_nonneg_right
      (show 108*gainConstant^2*coneConstant ≤ 1728*gainConstant^2*coneConstant by
        nlinarith only [show 0 ≤ gainConstant^2*coneConstant by positivity]) hW
    have h''' := mul_le_mul_of_nonneg_left h (show 0 ≤ 108*gainConstant^2*coneConstant by positivity)
    linarith only [h'',h''']

private def baseEnergyConstant : ℝ := 3*gainConstant^2*(1+2*(2*Real.pi)^2)

private theorem baseEnergyConstant_pos : 0 < baseEnergyConstant := by
  unfold baseEnergyConstant
  have := gainConstant_pos
  positivity

private theorem low_energy_point {p : Law} (hp : Probability p) (e : Bool) (n : ℕ)
    {z s : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hs : |s| ≤ 1) :
    frequencyEnergy e p n z s ≤ baseEnergyConstant*((4:ℝ)^n)⁻¹^2 := by
  have h := frequencyEnergy_le (abs_nonneg (invScale n*s)) (multiplier_low hp n hz s)
    (multiplierGrad_low hp n z s) e
  rw [max_eq_left hs,one_pow,mul_one] at h
  have hp' : |invScale n*s| ≤ ((4:ℝ)^n)⁻¹ := by
    rw [abs_mul,abs_of_pos (invScale_pos n),invScale_eq]
    exact mul_le_of_le_one_right (by positivity) hs
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hp' 2
  have hJ := jetEnergy_point_le hp n (z*s) ((1-z)*s)
  have hM := mul_le_mul h₂ hJ (jetEnergy_nonneg _ _ _ _) (by positivity)
  refine h.trans ?_
  unfold baseEnergyConstant
  linarith only [mul_le_mul_of_nonneg_left hM (show 0 ≤ 3*gainConstant^2 by positivity)]

private theorem high_energy_point {p : Law} (hp : Probability p) (e : Bool) (n : ℕ)
    (z : ℝ) {s : ℝ} (hs : 1 ≤ |s|) :
    frequencyEnergy e p n z s ≤ baseEnergyConstant*((4:ℝ)^n)^4 * (s^2)⁻¹ := by
  have hs₀ : 0 < |s| := by linarith
  have hs' := abs_pos.mp hs₀
  have h := frequencyEnergy_le (sq_nonneg (|invScale n*s|)⁻¹)
    (multiplier_high hp n z hs') (multiplierGrad_high hp n z hs') e
  rw [max_eq_right hs,abs_mul,abs_of_pos (invScale_pos n),invScale_eq,mul_inv_rev,inv_inv,
    ← div_eq_inv_mul,← pow_mul] at h
  norm_num at h
  have hJ := jetEnergy_point_le hp n (z*s) ((1-z)*s)
  refine h.trans ?_
  have hB : |s|^freqOrder e * ((4:ℝ)^n/|s|)^4 ≤ ((4:ℝ)^n)^4*(s^2)⁻¹ := by
    rw [← sq_abs,div_pow]
    cases e
    · norm_num [freqOrder]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply inv_anti₀ (by positivity)
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hs 2
      nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg |s|),sq_abs s]
    · simp only [freqOrder,reduceIte]
      field_simp
      exact le_rfl
  have hM := mul_le_mul hB hJ (jetEnergy_nonneg _ _ _ _) (by positivity)
  unfold baseEnergyConstant
  linarith only [mul_le_mul_of_nonneg_left hM (show 0 ≤ 3*gainConstant^2 by positivity)]

private theorem frequency_integrable {p : Law} (hp : Probability p) (e : Bool) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (neg : Bool) :
    Integrable (Function.uncurry (fun z s => frequencyEnergy e p n z (orient neg s)))
      ((volume.restrict (Icc a b)).prod volume) := by
  let T := (4:ℝ)^n
  let K := 2*baseEnergyConstant*T^4
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT₀ : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hK₀ := baseEnergyConstant_pos.le
  let ρ : Measure ℝ := volume.restrict (Icc a b)
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) ρ := integrableOn_const measure_Icc_lt_top.ne
  have h2 := integrable_inv_one_add_sq.const_mul K
  have hi := h1.mul_prod h2
  apply hi.mono' (oriented_energy_continuous e p n neg).aestronglyMeasurable
  have hmem : ∀ᵐ w : ℝ × ℝ ∂ρ.prod volume, w.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with w hw
  obtain ⟨z,s⟩ := w
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨ha.trans hw.1,hw.2.trans hb⟩
  have hs : (orient neg s)^2 = s^2 := by cases neg <;> simp [orient]
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs,abs_of_nonneg (frequencyEnergy_nonneg _ _ _ _ _)]
  change frequencyEnergy e p n z (orient neg s) ≤ 1*(K*(1+s^2)⁻¹)
  rw [one_mul,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1+s^2)).mpr
  by_cases hl : |orient neg s| ≤ 1
  · have hlow := low_energy_point hp e n hz hl
    have hS := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs,hs,one_pow] at hS
    have hi : T⁻¹^2 ≤ T^4 := by
      have hu := inv_le_one_of_one_le₀ hT
      exact (pow_le_one₀ (inv_nonneg.mpr hT₀.le) hu).trans (one_le_pow₀ hT)
    have hk := mul_le_mul hlow (show 1+s^2 ≤ 2 by linarith only [hS])
      (by positivity : 0 ≤ 1+s^2) (by positivity : 0 ≤ baseEnergyConstant*T⁻¹^2)
    have hk' := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*baseEnergyConstant by positivity)
    dsimp only [K]
    linarith only [hk,hk']
  · have hu : 1 ≤ |orient neg s| := le_of_not_ge hl
    have hhigh := high_energy_point hp e n z hu
    have hS := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hu 2
    rw [sq_abs,hs,one_pow] at hS
    rw [hs] at hhigh
    have hs₀ : 0 < s^2 := by linarith
    have hk := mul_le_mul hhigh (show 1+s^2 ≤ 2*s^2 by linarith only [hS])
      (by positivity : 0 ≤ 1+s^2) (by positivity : 0 ≤ baseEnergyConstant*T^4*(s^2)⁻¹)
    refine hk.trans_eq ?_
    dsimp only [K]
    change baseEnergyConstant * T^4 * (s^2)⁻¹ * (2*s^2) = _
    rw [show baseEnergyConstant * T^4 * (s^2)⁻¹ * (2*s^2) =
      (2*baseEnergyConstant*T^4)*((s^2)⁻¹ * s^2) by ring,
      inv_mul_cancel₀ hs₀.ne',mul_one]

theorem frequencyEnergy_integral_bound {p : Law} (hp : Probability p) {c : ℝ}
    (hc : (1/9:ℝ) ≤ c) (hcoll : ∀ j, collision p j = c^j)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (e : Bool) (n : ℕ) :
    (∫ z in Icc a b, ∫ s, frequencyEnergy e p n z s) ≤
      (2*baseEnergyConstant+8*(1728*gainConstant^2*coneConstant))*
        ((4:ℝ)^n)^(1+freqOrder e)*c^n := by
  let F (neg : Bool) (s : ℝ) := ∫ z in Icc a b, frequencyEnergy e p n z (orient neg s)
  have hi (neg : Bool) : Integrable (F neg) := by
    have h := (frequency_integrable hp e n ha hb neg).integral_prod_right
    exact h
  have hB (neg : Bool) :
      (∫ s in Ioi 1, F neg s) ≤ 4*(1728*gainConstant^2*coneConstant)*((4:ℝ)^n)^(1+freqOrder e)*c^n := by
    have hK := coneConstant_pos.le
    have hK' : 0 ≤ 1728*gainConstant^2*coneConstant := by positivity
    have hc' : 0 ≤ c := by linarith only [hc]
    have iOn : IntegrableOn (F neg) (Ioi 1) := (hi neg).integrableOn
    apply integral_shellWeight_bound hK' hc' e n iOn
    intro q
    have hq : (4:ℝ)^q ≤ (4:ℝ)^(q+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ q)
    let E (z s : ℝ) := frequencyEnergy e p n z (orient neg s)
    have hcE : Continuous E.uncurry := oriented_energy_continuous e p n neg
    have hC : IsCompact (uIcc a b ×ˢ uIcc ((4:ℝ)^q) ((4:ℝ)^(q+1))) :=
      isCompact_uIcc.prod isCompact_uIcc
    have hci : IntegrableOn E.uncurry (uIcc a b ×ˢ uIcc ((4:ℝ)^q) ((4:ℝ)^(q+1))) :=
      hcE.continuousOn.integrableOn_compact hC
    simp_rw [F,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
    rw [← intervalIntegral_intervalIntegral_swap
      (hci.mono_set (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
    exact shell_bound hp hc hcoll ha hab hb e neg n q
  have hcen : (∫ s in Ioc (-1:ℝ) 1, F false s) ≤
      2*baseEnergyConstant*((4:ℝ)^n)^(1+freqOrder e)*c^n := by
    let T := (4:ℝ)^n
    have hcomp : T⁻¹^2 ≤ T^(1+freqOrder e)*c^n := by
      have hb' : (1/16:ℝ) ≤ (4:ℝ)^(1+freqOrder e)*c := by
        cases e <;> norm_num [freqOrder] <;> linarith only [hc]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/16) hb' n
      rw [mul_pow,← pow_mul,Nat.mul_comm (1+freqOrder e),pow_mul] at hh
      have hL : T⁻¹^2 = (1/16:ℝ)^n := by
        dsimp [T]
        rw [inv_pow,← pow_mul,Nat.mul_comm n 2,pow_mul,← inv_pow]
        norm_num [one_div]
      exact hL.trans_le hh
    let A := baseEnergyConstant*(T^(1+freqOrder e)*c^n)
    have hc₀ : 0 ≤ c := by linarith only [hc]
    have hK := baseEnergyConstant_pos.le
    have hpt (s : ℝ) (hs : s ∈ Ioc (-1:ℝ) 1) : F false s ≤ A := by
      have hS : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2⟩
      have hH (z : ℝ) (hz : z ∈ Icc a b) : frequencyEnergy e p n z s ≤ A :=
        (low_energy_point hp e n ⟨ha.trans hz.1,hz.2.trans hb⟩ hS).trans
          (mul_le_mul_of_nonneg_left hcomp baseEnergyConstant_pos.le)
      have hm : Continuous (fun z : ℝ => (z,s)) := continuous_id.prodMk continuous_const
      have hcE := (continuous_frequencyEnergy e p n).comp hm
      have hI : IntegrableOn (fun z => frequencyEnergy e p n z s) (Icc a b) :=
        hcE.continuousOn.integrableOn_compact isCompact_Icc
      have h := setIntegral_mono_on hI (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hH
      rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h
      exact h.trans (mul_le_of_le_one_left (by dsimp [A]; positivity) (by linarith))
    have h := setIntegral_mono_on (hi false).integrableOn
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hpt
    rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)] at h
    dsimp only [A,T] at h
    linarith only [h]
  change (∫ z in Icc a b, ∫ s, frequencyEnergy e p n z (orient false s)) ≤ _
  rw [integral_integral_swap (frequency_integrable hp e n ha hb false)]
  change (∫ s, F false s) ≤ _
  have hsplit : (∫ s, F false s) = (∫ s in Iic (-1:ℝ), F false s) +
      (∫ s in Ioc (-1:ℝ) 1, F false s) + (∫ s in Ioi 1, F false s) := by
    rw [← setIntegral_univ,← Iic_union_Ioi (a := (1:ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi false).integrableOn (hi false).integrableOn,
      ← Iic_union_Ioc_eq_Iic (a := (-1:ℝ)) (b := 1) (by norm_num),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hi false).integrableOn (hi false).integrableOn]
  have hneg : (∫ s in Iic (-1:ℝ), F false s) = ∫ s in Ioi (1:ℝ), F true s :=
    (integral_comp_neg_Ioi 1 (F false)).symm
  rw [hsplit,hneg]
  linarith only [hB true,hcen,hB false]

theorem frequencyEnergy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : Law}, Probability p → ∀ {c : ℝ}, (1/9:ℝ) ≤ c →
      (∀ j, collision p j = c^j) → ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ (e : Bool) (n : ℕ),
      (∫ z in Icc a b, ∫ s, frequencyEnergy e p n z s) ≤
        C*((4:ℝ)^n)^(1+freqOrder e)*c^n := by
  refine ⟨2*baseEnergyConstant+8*(1728*gainConstant^2*coneConstant), ?_, ?_⟩
  · have := baseEnergyConstant_pos
    have := coneConstant_pos
    positivity
  · intro p hp c hc hcoll a b ha hab hb e n
    exact frequencyEnergy_integral_bound hp hc hcoll ha hab hb e n

end Favard.CorrelatedPlanar
