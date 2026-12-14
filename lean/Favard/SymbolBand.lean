import Favard.FrequencyProduct
import Favard.FrozenSymbol

/-! Frequency-shell estimates for successive frozen Fourier symbols. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

def symbolBandWeight (l q : ℕ) : ℝ :=
  if q ≤ l then (1/256:ℝ)^(l-q) else (1/256:ℝ)^(q-l)

def symbolBandConstant : ℝ := (20*Real.pi^2)^2*1280*frequencyProductConstant

theorem symbolBandConstant_pos : 0 < symbolBandConstant := by
  unfold symbolBandConstant
  have := frequencyProductConstant_pos
  positivity

theorem symbolBandWeight_pos (l q : ℕ) : 0 < symbolBandWeight l q := by
  unfold symbolBandWeight
  split <;> positivity

private theorem scale4_ratio {a b : ℕ} (hab : a ≤ b) :
    ((4:ℝ)^a / (4:ℝ)^b)^4 = (1/256:ℝ)^(b-a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left, pow_add, div_mul_eq_div_div, div_self (by positivity), div_pow,
    one_pow, ← pow_mul, Nat.mul_comm k 4, pow_mul, div_pow, one_pow]
  norm_num

private theorem multiplier_on_band (l q : ℕ) {s : ℝ} (hs : s ∈ Set.Icc ((4:ℝ)^q) ((4:ℝ)^(q+1))) :
    min ((|s|/(4:ℝ)^l)^4) (((4:ℝ)^l/|s|)^4) ≤ 256 * symbolBandWeight l q := by
  have hR : (0:ℝ) < 4^q := by positivity
  have hspos := hR.trans_le hs.1
  rw [abs_of_pos hspos]
  by_cases h : q ≤ l
  · simp only [symbolBandWeight, h, ↓reduceIte]
    refine (min_le_left _ _).trans ?_
    have hp : s/(4:ℝ)^l ≤ 4*((4:ℝ)^q/4^l) := by
      have hb := div_le_div_of_nonneg_right hs.2 (show 0 ≤ (4:ℝ)^l by positivity)
      simpa only [pow_succ', mul_div_assoc] using hb
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ s/(4:ℝ)^l) hp 4
    rw [mul_pow, scale4_ratio h] at h4
    norm_num at h4
    exact h4
  · simp only [symbolBandWeight, h, ↓reduceIte]
    refine (min_le_right _ _).trans ?_
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ (4:ℝ)^l/s)
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ (4:ℝ)^l) hR hs.1) 4
    rw [scale4_ratio (Nat.le_of_not_ge h)] at h4
    exact h4.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

private theorem symbolAverage_mono {m : ℕ} {f g : ℝ → ℝ → ℝ}
    (h : ∀ u v : DifferenceWord m, f (kernelA u) (kernelB v) ≤ g (kernelA u) (kernelB v)) :
    kernelAverage m f ≤ kernelAverage m g := mul_le_mul_of_nonneg_left
      (sum_le_sum fun u _ => sum_le_sum fun v _ => h u v) (sq_nonneg _)

private theorem symbolAverage_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ → ℝ) :
    kernelAverage m (fun A B => c * f A B) = c * kernelAverage m f := by
  unfold kernelAverage
  simp_rw [← mul_sum]
  ring

private theorem symbolAverage_add (m : ℕ) (f g : ℝ → ℝ → ℝ) :
    kernelAverage m (fun A B => f A B + g A B) = kernelAverage m f + kernelAverage m g := by
  simp [kernelAverage, sum_add_distrib, mul_add]

private theorem symbol_ratio_mem {m : ℕ} (u v : DifferenceWord m) :
    kernelA u/(kernelA u+kernelB v) ∈ Set.Icc (0:ℝ) 1 := by
  have ha := kernelA_mem_Icc u
  have hb := kernelB_mem_Icc v
  have hk := kernelScale_pos m
  exact ⟨div_nonneg (by linarith [ha.1]) (by linarith [ha.1,hb.1]),
    (div_le_one (by linarith [ha.1,hb.1])).mpr (by linarith [hb.1])⟩

private theorem frequencyProduct_four_band {l m : ℕ} (hlm : l ≤ m) (q : ℕ) :
    kernelAverage m (fun A B => ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), frequencyProduct l (A/(A+B)) s) ≤
    5*frequencyProductConstant*(16:ℝ)^q*(3/8:ℝ)^(3*min q l) := by
  let R := (4:ℝ)^q
  have hr : 0 < R := by dsimp [R]; positivity
  have hq : (4:ℝ)^min q l ≤ R := pow_le_pow_right₀ (by norm_num) (min_le_left q l)
  have h₁ := frequencyProduct_band ((min_le_right q l).trans hlm) (min_le_right q l) hq
  have h₂ := frequencyProduct_band ((min_le_right q l).trans hlm) (min_le_right q l)
    (hq.trans (show R ≤ 2*R by linarith))
  have hsplit (A B : ℝ) :
      (∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), frequencyProduct l (A/(A+B)) s) =
      (∫ s in R..2*R, frequencyProduct l (A/(A+B)) s) +
      (∫ s in 2*R..2*(2*R), frequencyProduct l (A/(A+B)) s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((continuous_frequencyProduct l _).intervalIntegrable _ _)
      ((continuous_frequencyProduct l _).intervalIntegrable _ _)]
    rw [pow_succ, show 2*(2*R) = (4:ℝ)^q*4 by dsimp [R]; ring]
  simp_rw [hsplit]
  rw [symbolAverage_add]
  have he : R^2 = (16:ℝ)^q := by
    dsimp [R]
    rw [← pow_mul, Nat.mul_comm q 2, pow_mul]
    norm_num
  rw [← he]
  linarith only [h₁,h₂]

/-- Squared norm of the Fourier symbol increment. -/
def symbolEnergy (l : ℕ) (z s : ℝ) : ℝ := ‖frozenSymbol (l+1) z s - frozenSymbol l z s‖^2

theorem symbolEnergy_nonneg (l : ℕ) (z s : ℝ) : 0 ≤ symbolEnergy l z s := sq_nonneg _

theorem continuous_symbolEnergy (l : ℕ) (z : ℝ) : Continuous (symbolEnergy l z) :=
  ((continuous_frozenSymbol (l+1) z).sub (continuous_frozenSymbol l z)).norm.pow 2

theorem symbolEnergy_even (l : ℕ) (z s : ℝ) : symbolEnergy l z (-s) = symbolEnergy l z s := by
  have he (k : ℕ) : frozenSymbol k z (-s) = frozenSymbol k z s := by
    unfold frozenSymbol
    simp only [fourier_scaledTent (by positivity : 0 < (4:ℝ)^k), neg_div, mul_neg, Real.sinc_neg,
      digitFourier_neg]
  rw [symbolEnergy, symbolEnergy, he, he]

private theorem symbolEnergy_le (l : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    symbolEnergy l z s ≤ (20*Real.pi^2)^2 *
      min ((|s|/(4:ℝ)^l)^4) (((4:ℝ)^l/|s|)^4) * frequencyProduct l z s := by
  simpa only [symbolEnergy, frequencyProduct, neg_mul, digitFourier_neg] using norm_frozenSymbol_succ_sub_sq_le l hz s

private theorem frequencyProduct_le_one (l : ℕ) (z s : ℝ) : frequencyProduct l z s ≤ 1 := by
  have hu (x : ℝ) : ‖digitFourier l x‖ ≤ 1 := by
    have h := digitFourier_truncate (Nat.zero_le l) x
    have hc : Fintype.card (DiffWord 0) = 1 := by change Fintype.card Unit = 1; simp
    simpa [digitFourier,fourierAtom,phaseRate,diffPrefixWeight,diffPrefixCenter,diffPrefixCode,hc] using h
  simpa only [frequencyProduct, one_pow, mul_one] using
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu ((1-z)*s)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hu (z*s)) 2) (sq_nonneg _) (by norm_num)

theorem symbolEnergy_low (l m : ℕ) :
    kernelAverage m (fun A B => ∫ s in (0:ℝ)..1, symbolEnergy l (A/(A+B)) s) ≤
      (20*Real.pi^2)^2 * (1/256:ℝ)^l := by
  let C := (20*Real.pi^2)^2 * (1/256:ℝ)^l
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hconst : kernelAverage m (fun _ _ => C) = C := by
    simpa [kernelAverage_one] using symbolAverage_mul m C (fun _ _ => 1)
  refine (symbolAverage_mono (g := fun _ _ => C) ?_).trans_eq hconst
  intro u v
  have hz := symbol_ratio_mem u v
  let z := kernelA u/(kernelA u+kernelB v)
  have hpt (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : symbolEnergy l z s ≤ C := by
    have hp : (s/(4:ℝ)^l)^4 ≤ (1/256:ℝ)^l := by
      have h := pow_le_pow_left₀ (div_nonneg hs.1 (by positivity : 0 ≤ (4:ℝ)^l))
        (div_le_div_of_nonneg_right hs.2 (by positivity : 0 ≤ (4:ℝ)^l)) 4
      simpa only [pow_zero, Nat.sub_zero] using
        h.trans_eq (by simpa only [pow_zero, Nat.sub_zero] using scale4_ratio (Nat.zero_le l))
    have hw : min ((|s|/4^l)^4) (((4:ℝ)^l/|s|)^4) ≤ (1/256:ℝ)^l := by
      rw [abs_of_nonneg hs.1]
      exact (min_le_left _ _).trans hp
    refine (symbolEnergy_le l hz s).trans ?_
    simpa only [C, mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg (20*Real.pi^2)))
      (frequencyProduct_le_one l z s) (frequencyProduct_nonneg l z s) hc
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    ((continuous_symbolEnergy l z).intervalIntegrable (μ := volume) _ _) intervalIntegrable_const hpt
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hi

theorem symbolEnergy_band {l m : ℕ} (hlm : l ≤ m) (q : ℕ) :
    kernelAverage m (fun A B => ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), symbolEnergy l (A/(A+B)) s) ≤
      symbolBandConstant * 16^q * (3/8:ℝ)^(3*min q l) * symbolBandWeight l q := by
  let c := (20*Real.pi^2)^2 * (256*symbolBandWeight l q)
  have hc : 0 ≤ c := by dsimp [c]; have := symbolBandWeight_pos l q; positivity
  have hle : (4:ℝ)^q ≤ (4:ℝ)^(q+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hcomp : kernelAverage m (fun A B => ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), symbolEnergy l (A/(A+B)) s) ≤
      c * kernelAverage m (fun A B => ∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), frequencyProduct l (A/(A+B)) s) := by
    rw [← symbolAverage_mul]
    apply symbolAverage_mono
    intro u v
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hle ((continuous_symbolEnergy l _).intervalIntegrable _ _)
      (((continuous_frequencyProduct l _).intervalIntegrable _ _).const_mul _)
    intro s hs
    exact (symbolEnergy_le l (symbol_ratio_mem u v) s).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (multiplier_on_band l q hs) (sq_nonneg _))
        (frequencyProduct_nonneg l _ s))
  refine (hcomp.trans (mul_le_mul_of_nonneg_left (frequencyProduct_four_band hlm q) hc)).trans_eq ?_
  dsimp [c,symbolBandConstant]
  ring

end Favard
