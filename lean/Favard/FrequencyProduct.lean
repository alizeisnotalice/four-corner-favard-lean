import Favard.AngularBin
import Favard.SpectralBins

/-! The positive-frequency annulus estimate for the product of the two
finite difference-law Fourier transforms in angle-density. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard

def frequencyProduct (l : ℕ) (z s : ℝ) : ℝ :=
  ‖digitFourier l ((1-z)*s)‖^2 * ‖digitFourier l (z*s)‖^2

theorem frequencyProduct_nonneg (l : ℕ) (z s : ℝ) : 0 ≤ frequencyProduct l z s :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem continuous_frequencyProduct (l : ℕ) (z : ℝ) : Continuous (frequencyProduct l z) :=
  (((continuous_digitFourier l).comp (continuous_const.mul continuous_id)).norm.pow 2).mul
    (((continuous_digitFourier l).comp (continuous_const.mul continuous_id)).norm.pow 2)

def frequencyProductConstant : ℝ := 784*(12*(1+(2*Real.pi)^2))^2

theorem frequencyProductConstant_pos : 0 < frequencyProductConstant := by
  unfold frequencyProductConstant
  positivity

private theorem max_at (l : ℕ) (a t : ℝ) (ht : t ∈ Set.Icc a (a+1)) :
    ‖digitFourier l t‖^2 ≤ unitSquareMax (digitFourier l) a :=
  le_csSup (isCompact_Icc.bddAbove_image ((continuous_digitFourier l).norm.pow 2).continuousOn)
    ⟨t,ht,rfl⟩

private theorem max_nonneg (l : ℕ) (a : ℝ) : 0 ≤ unitSquareMax (digitFourier l) a :=
  (sq_nonneg _).trans (max_at l a a ⟨le_rfl, by linarith⟩)

private theorem bins_cover (l : ℕ) {N : ℕ} {R z : ℝ}
    (hR : 0 ≤ R) (hN : 2*R < N) (hz : z ∈ Set.Icc 0 1) :
    (∫ s in R..2*R, frequencyProduct l z s) ≤
      ∑ i ∈ range N, ∑ j ∈ range N, ∫ s in angularBinSet R i j z, frequencyProduct l z s := by
  let f := frequencyProduct l z
  let B (i j : ℕ) := angularBinSet R i j z
  have hc := continuous_frequencyProduct l z
  have hd : IntegrableOn f (Set.Icc R (2*R)) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hi (i j : ℕ) : Integrable ((B i j).indicator f) :=
    (integrable_indicator_iff (measurableSet_angularBinSet ..)).2
      (hd.mono_set (fun _ h => h.1))
  have hnon (i j : ℕ) (s : ℝ) : 0 ≤ (B i j).indicator f s :=
    indicator_nonneg (fun x _ => frequencyProduct_nonneg l z x) _
  have hint (i : ℕ) := integrable_finsetSum (range N) (fun j _ => hi i j)
  have hbin : ∀ t ∈ Set.Icc (0:ℝ) (2*R), ∃ i ∈ range N, t ∈ Set.Icc (i:ℝ) (i+1) := by
    intro t ht
    exact ⟨⌊t⌋₊, mem_range.mpr ((Nat.floor_lt ht.1).mpr (ht.2.trans_lt hN)),
      Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
  have hpt (s : ℝ) : (Set.Icc R (2*R)).indicator f s ≤
      ∑ i ∈ range N, ∑ j ∈ range N, (B i j).indicator f s := by
    by_cases hs : s ∈ Set.Icc R (2*R)
    · have hs₀ := hR.trans hs.1
      have hy := mul_nonneg hz.1 hs₀
      have hx := mul_nonneg (sub_nonneg.mpr hz.2) hs₀
      obtain ⟨i,hi',hix⟩ := hbin ((1-z)*s) ⟨hx,by linarith [hs.2]⟩
      obtain ⟨j,hj',hjy⟩ := hbin (z*s) ⟨hy,by linarith [hs.2]⟩
      have hbij : s ∈ B i j := ⟨hs,hix,hjy⟩
      rw [indicator_of_mem hs, ← indicator_of_mem hbij f]
      exact (single_le_sum (fun j _ => hnon i j s) hj').trans
        (single_le_sum (fun i _ => sum_nonneg fun j _ => hnon i j s) hi')
    · rw [indicator_of_notMem hs]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => hnon i j s
  have h := integral_mono (hd.integrable_indicator measurableSet_Icc)
    (integrable_finsetSum (range N) (fun i _ => hint i)) hpt
  rw [integral_indicator measurableSet_Icc, integral_finsetSum (range N) (fun i _ => hint i)] at h
  have hInt (i j : ℕ) : (∫ s, (B i j).indicator f s) = ∫ s in angularBinSet R i j z, f s :=
    integral_indicator (measurableSet_angularBinSet ..)
  simp_rw [integral_finsetSum (range N) (fun j _ => hi _ j), hInt] at h
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  exact h

private theorem average_sum (m : ℕ) {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ → ℝ) :
    kernelAverage m (fun A B => ∑ i ∈ I, f i A B) = ∑ i ∈ I, kernelAverage m (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [kernelAverage]
  | insert i I hi ih =>
    simp_rw [sum_insert hi]
    unfold kernelAverage at *
    simp_rw [sum_add_distrib, mul_add]
    rw [ih]

/-- The third factor (3/8)^q comes from the mass of a pair of angular bins.
The first two factors come from the sums of the one-dimensional unit maxima. -/
theorem frequencyProduct_band {q m l : ℕ} {R : ℝ} (hm : q ≤ m) (hl : q ≤ l)
    (hR : (4:ℝ)^q ≤ R) :
    kernelAverage m (fun A B => ∫ s in R..2*R, frequencyProduct l (A/(A+B)) s) ≤
      frequencyProductConstant * R^2 * (3/8:ℝ)^(3*q) := by
  let N := ⌊2*R⌋₊+1
  let U (i : ℕ) := unitSquareMax (digitFourier l) i
  let δ := (3/8:ℝ)^q
  have hd : 0 ≤ δ := by dsimp [δ]; positivity
  have hR₁ := (one_le_pow₀ (by norm_num : (1:ℝ)≤4) : 1 ≤ (4:ℝ)^q).trans hR
  have hN : 2*R < N := by simpa [N] using Nat.lt_floor_add_one (2*R)
  have hN' : (N:ℝ) ≤ 3*R := by
    dsimp [N]
    push_cast
    linarith [Nat.floor_le (by linarith : (0:ℝ) ≤ 2*R)]
  have hmax (i j : ℕ) : kernelAverage m (fun A B =>
      ∫ s in angularBinSet R i j (A/(A+B)), frequencyProduct l (A/(A+B)) s) ≤
      U i * U j * (784*δ) := by
    apply angularBin_weighted hm hR (i:ℝ) (j:ℝ) (fun A B => frequencyProduct l (A/(A+B)))
      (mul_nonneg (max_nonneg l _) (max_nonneg l _))
    · intro u v
      have hi := (continuous_frequencyProduct l ((kernelA u)/(kernelA u+kernelB v))).continuousOn
        (s := Set.Icc R (2*R)) |>.integrableOn_compact isCompact_Icc (μ := volume)
      exact hi.mono_set (fun _ h => h.1)
    · intro u v s hs
      exact mul_le_mul (max_at l i _ hs.2.1) (max_at l j _ hs.2.2) (sq_nonneg _) (max_nonneg _ _)
  have hcover : kernelAverage m (fun A B => ∫ s in R..2*R, frequencyProduct l (A/(A+B)) s) ≤
      kernelAverage m (fun A B => ∑ i ∈ range N, ∑ j ∈ range N,
        ∫ s in angularBinSet R i j (A/(A+B)), frequencyProduct l (A/(A+B)) s) := by
    unfold kernelAverage
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (sq_nonneg _)
    have ha := kernelA_mem_Icc u
    have hb := kernelB_mem_Icc v
    have hk := kernelScale_pos m
    have hz : kernelA u/(kernelA u+kernelB v) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [ha.1]) (by linarith [ha.1,hb.1]),
        (div_le_one (by linarith [ha.1,hb.1])).mpr (by linarith [hb.1])⟩
    exact bins_cover l (by linarith) hN hz
  simp_rw [average_sum] at hcover
  have hsum := hcover.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hmax i j)
  have hf : (∑ i ∈ range N, U i) ≤ (4*(1+(2*Real.pi)^2))*N*δ := by
    simpa only [zero_add] using digitFourier_unit_bins hl (hN := hR.trans (by linarith)) 0
  have hn : 0 ≤ ∑ i ∈ range N, U i := sum_nonneg fun i _ => max_nonneg l _
  have hfactor : 0 ≤ 4*(1+(2*Real.pi)^2)*δ := by positivity
  have hlim : (∑ i ∈ range N, U i) ≤ 12*(1+(2*Real.pi)^2)*R*δ := by
    linarith only [hf, mul_le_mul_of_nonneg_left hN' hfactor]
  have hsq := pow_le_pow_left₀ hn hlim 2
  simp_rw [← sum_mul, ← mul_sum] at hsum
  rw [← sum_mul] at hsum
  rw [show 3*q = q*3 by omega, pow_mul]
  unfold frequencyProductConstant
  change _ ≤ _ * R^2 * δ^3
  linarith only [hsum, mul_le_mul_of_nonneg_right hsq (show 0 ≤ 784*δ by positivity)]

end Favard
