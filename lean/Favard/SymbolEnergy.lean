import Favard.SymbolBand
import Favard.BandDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Whole-line Plancherel-side estimate for the frozen Fourier increments
in angle-density. All spatial frequencies use the same finite slope law. -/
noncomputable section
open MeasureTheory Set Filter Finset
namespace Favard

private theorem symbolRatio_mem {m : ℕ} (u v : DifferenceWord m) :
    kernelA u/(kernelA u+kernelB v) ∈ Set.Icc (0:ℝ) 1 := by
  have ha := kernelA_mem_Icc u
  have hb := kernelB_mem_Icc v
  have hk := kernelScale_pos m
  exact ⟨div_nonneg (by linarith [ha.1]) (by linarith [ha.1,hb.1]),
    (div_le_one (by linarith [ha.1,hb.1])).mpr (by linarith [hb.1])⟩

private theorem symbolEnergy_tail (l : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (hs : 1 < s) : symbolEnergy l z s ≤
      ((20*Real.pi^2)^2*((4:ℝ)^l)^4) * s^(-4:ℝ) := by
  have hu (x : ℝ) : ‖digitFourier l x‖ ≤ 1 := by
    have h := digitFourier_truncate (Nat.zero_le l) x
    have hc : Fintype.card (DiffWord 0) = 1 := by change Fintype.card Unit = 1; simp
    simpa [digitFourier,fourierAtom,phaseRate,diffPrefixWeight,diffPrefixCenter,diffPrefixCode,hc] using h
  have hf : ‖digitFourier l ((1-z)*s)‖^2 * ‖digitFourier l (-z*s)‖^2 ≤ 1 := by
    simpa only [one_pow,mul_one] using mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (hu ((1-z)*s)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hu (-z*s)) 2) (sq_nonneg _) (by norm_num)
  have hbase := norm_frozenSymbol_succ_sub_sq_le l hz s
  have hn := mul_le_mul (mul_le_mul_of_nonneg_left
    (min_le_right ((|s|/(4:ℝ)^l)^4) (((4:ℝ)^l/|s|)^4)) (sq_nonneg (20*Real.pi^2)))
    hf (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  change ‖_‖^2 ≤ _
  refine (hbase.trans hn).trans_eq ?_
  rw [mul_one,abs_of_pos (by linarith), Real.rpow_neg (by linarith : 0 ≤ s),
    show s^(4:ℝ) = s^(4:ℕ) by norm_cast, div_pow]
  ring

theorem integrable_symbolEnergy (l : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Integrable (symbolEnergy l z) := by
  have h₁ : IntegrableOn (symbolEnergy l z) (Set.Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ)< -1) zero_lt_one).const_mul
      ((20*Real.pi^2)^2*((4:ℝ)^l)^4)).mono' (continuous_symbolEnergy l z).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (symbolEnergy_nonneg _ _ _)]
    exact symbolEnergy_tail l hz hs
  have h₀ : IntegrableOn (symbolEnergy l z) (Set.Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1)]
    exact ((continuous_symbolEnergy l z).intervalIntegrable (μ := volume) 0 1).1.union h₁
  have hneg : IntegrableOn (symbolEnergy l z) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp only [Function.comp_def, symbolEnergy_even, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h₀
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  exact hneg.union h₀

/-- The integrals and the slope average commute for both Lebesgue measure
and its restrictions to intervals. -/
private theorem integrate_symbol_average (l m : ℕ) (μ : Measure ℝ)
    (hi : ∀ u v : DifferenceWord m, Integrable (symbolEnergy l (kernelA u/(kernelA u+kernelB v))) μ) :
    (∫ s, kernelAverage m (fun A B => symbolEnergy l (A/(A+B)) s) ∂μ) =
      kernelAverage m (fun A B => ∫ s, symbolEnergy l (A/(A+B)) s ∂μ) := by
  unfold kernelAverage
  rw [integral_const_mul]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hi u v))]
  simp_rw [integral_finsetSum _ (fun v _ => hi _ v)]

theorem integral_kernelAverage_symbolEnergy (l m : ℕ) :
    (∫ s, kernelAverage m (fun A B => symbolEnergy l (A/(A+B)) s)) =
      kernelAverage m (fun A B => ∫ s, symbolEnergy l (A/(A+B)) s) :=
  integrate_symbol_average l m _ (fun u v => integrable_symbolEnergy _ (symbolRatio_mem u v))

private theorem interval_kernelAverage_symbolEnergy (l m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, kernelAverage m (fun A B => symbolEnergy l (A/(A+B)) s)) =
      kernelAverage m (fun A B => ∫ s in a..b, symbolEnergy l (A/(A+B)) s) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integrate_symbol_average l m _ (fun u v => (integrable_symbolEnergy _ (symbolRatio_mem u v)).restrict)

theorem integrable_kernelAverage_symbolEnergy (l m : ℕ) :
    Integrable (fun s => kernelAverage m (fun A B => symbolEnergy l (A/(A+B)) s)) :=
  (integrable_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ =>
    integrable_symbolEnergy l (symbolRatio_mem u v)))).const_mul _

def symbolEnergyConstant : ℝ := 2*((20*Real.pi^2)^2 + 4*symbolBandConstant)

theorem symbolEnergyConstant_pos : 0 < symbolEnergyConstant := by
  unfold symbolEnergyConstant
  have := symbolBandConstant_pos
  positivity

theorem integral_symbolEnergy_average_bound {l m : ℕ} (hlm : l ≤ m) :
    (∫ s, kernelAverage m (fun A B => symbolEnergy l (A/(A+B)) s)) ≤
      symbolEnergyConstant*(27/32:ℝ)^l := by
  let F : ℝ → ℝ := fun s => kernelAverage m (fun A B => symbolEnergy l (A/(A+B)) s)
  have hi : Integrable F := integrable_kernelAverage_symbolEnergy l m
  have hpos : (∫ s in Set.Ioi 1, F s) ≤ 4*symbolBandConstant*(27/32:ℝ)^l := by
    apply integral_bandDecay_bound symbolBandConstant_pos.le l hi.integrableOn
    intro q
    dsimp only [F]
    rw [interval_kernelAverage_symbolEnergy _ _ (pow_le_pow_right₀ (by norm_num) (Nat.le_succ q))]
    exact (symbolEnergy_band hlm q).trans_eq (by unfold bandDecay symbolBandWeight; ring)
  have hlow : (∫ s in (0:ℝ)..1, F s) ≤ (20*Real.pi^2)^2*(27/32:ℝ)^l := by
    dsimp only [F]
    rw [interval_kernelAverage_symbolEnergy _ _ zero_le_one]
    exact (symbolEnergy_low l m).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (sq_nonneg _))
  have hpart := intervalIntegral.integral_interval_add_Ioi (a := (0:ℝ)) (b := (1:ℝ))
    hi.integrableOn hi.integrableOn
  have he : (fun s => F |s|) = F := by
    funext s
    rcases le_total (0:ℝ) s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      simp only [F,kernelAverage,symbolEnergy_even]
  have hsym : (∫ s, F s) = 2*∫ s in Set.Ioi 0, F s := by
    simpa only [he] using (integral_comp_abs (f := F))
  change (∫ s, F s) ≤ _
  rw [hsym]
  unfold symbolEnergyConstant
  linarith only [hpart,hpos,hlow]

end Favard
