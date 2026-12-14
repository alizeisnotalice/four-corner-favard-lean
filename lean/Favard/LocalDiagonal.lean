import Favard.ProjectionLaw
import Favard.Delay

/-! Localized-energy (3). The diagonal is indexed by the common prefix;
each of its summands contains the entire remaining subtree. The other
summands retain both distinct prefix labels. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal ENNReal
namespace Favard

/-- Descendant count for a fixed prefix. -/
def prefixCount (b s i : ℕ) (t x : ℝ) : ℝ := Z s t ((4:ℝ)^b*(x-prefixStart b i t))

/-- Contribution from pairs with the same length-b prefix. -/
def prefixDiagonal (b s : ℕ) (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  ((4:ℝ)^b)⁻¹ * ∑ i ∈ range (4^b), ∫ y, g (prefixMap b i t y) * Z s t y ^ 2

/-- Contribution from ordered pairs with distinct length-b prefixes. -/
def prefixOffDiagonal (b s : ℕ) (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range (4^b), ∑ k ∈ (range (4^b)).erase i,
    ∫ x, g x * (prefixCount b s i t x * prefixCount b s k t x)

private theorem prefixDiagonal_change (b s i : ℕ) (t : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x * (prefixCount b s i t x)^2) =
      ((4:ℝ)^b)⁻¹ * ∫ y, g (prefixMap b i t y) * Z s t y ^ 2 := by
  let f := fun y => g (prefixMap b i t y) * Z s t y ^ 2
  have he (x : ℝ) : g x * (prefixCount b s i t x)^2 =
      f ((4:ℝ)^b * (x-prefixStart b i t)) := by
    change g x * _ = g (prefixStart b i t + ((4:ℝ)^b * (x-prefixStart b i t))/(4:ℝ)^b) * _
    rw [mul_div_cancel_left₀ _ (by positivity : (4:ℝ)^b ≠ 0), add_sub_cancel]
    rfl
  simp_rw [he]
  rw [integral_sub_right_eq_self (fun x : ℝ => f ((4:ℝ)^b*x)),
    Measure.integral_comp_mul_left f, abs_of_pos (by positivity), smul_eq_mul]

/-- Exact weighted decomposition at any split depth, for arbitrary slope.
It applies separately at levels i and i+1 with the same prefix split. -/
theorem delayEnergy_prefix_decomposition (b s : ℕ) (t : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    delayEnergy (s+b) t g = prefixDiagonal b s t g + prefixOffDiagonal b s t g := by
  let S := range (4^b)
  let f := fun (i k : ℕ) (x : ℝ) => g x * (prefixCount b s i t x * prefixCount b s k t x)
  have hz (i : ℕ) : Integrable (prefixCount b s i t) :=
    ((integrable_Z s t).comp_mul_left' (R := (4:ℝ)^b) (by positivity)).comp_sub_right _
  have hi (i k : ℕ) : Integrable (f i k) := by
    apply ((hz i).mul_bdd (hz k).aestronglyMeasurable (c := (4:ℝ)^s) _).bdd_mul
      hg.aestronglyMeasurable (c := 1) (Eventually.of_forall (fun x => hb x))
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, prefixCount, abs_of_nonneg (Z_nonneg _ _ _)]
      exact Z_le_pow _ _ _
  have hpoint (x : ℝ) : g x * Z (s+b) t x ^ 2 = ∑ i ∈ S, ∑ k ∈ S, f i k x := by
    rw [Z_prefix_expansion, copySum, sq, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    rfl
  unfold delayEnergy
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
  simp_rw [integral_finsetSum _ (fun k _ => hi _ k)]
  have hdiag (i : ℕ) : (∫ x, f i i x) =
      ((4:ℝ)^b)⁻¹ * ∫ y, g (prefixMap b i t y) * Z s t y^2 := by
    simpa only [f, sq] using prefixDiagonal_change b s i t g
  unfold prefixDiagonal prefixOffDiagonal
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hdiag, ← Finset.add_sum_erase S (fun k => ∫ x, f i k x) hi]

/-- The projected probability average of the test on one prefix. -/
def prefixMean (b i : ℕ) (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ z, g (prefixMap b i t z) ∂projectionLaw t

private theorem bounded_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hb)

theorem projectionLaw_integral_prefixMean (b : ℕ) {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    (∫ x, g x ∂projectionLaw t) = ((4:ℝ)^b)⁻¹ * ∑ i ∈ range (4^b), prefixMean b i t g := by
  nth_rw 1 [projectionLaw_prefix_mixture b ht]
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => bounded_integrable hg hb)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, inv_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact integral_map (measurable_prefixMap b i t).aemeasurable hg.aestronglyMeasurable

private theorem prefixMean_variation (b i : ℕ) {t : ℝ} (ht : 0 ≤ t) {K : ℝ≥0}
    {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    |g (prefixMap b i t y) - prefixMean b i t g| ≤ (K:ℝ) * ((4:ℝ)^b)⁻¹ := by
  let F := prefixMap b i t
  have hg : Integrable (fun z => g (F z)) (projectionLaw t) :=
    bounded_integrable (hL.continuous.measurable.comp (measurable_prefixMap _ _ _)) (fun z => hb _)
  have he : g (F y) - prefixMean b i t g =
      ∫ z, g (F y) - g (F z) ∂projectionLaw t := by
    rw [integral_sub (integrable_const _) hg, integral_const]
    simp [prefixMean, F]
  rw [he]
  have hfull : ∀ᵐ z ∂projectionLaw t, ‖g (F y) - g (F z)‖ ≤ (K:ℝ) * ((4:ℝ)^b)⁻¹ := by
    filter_upwards [projectionLaw_ae_unit ht] with z hz
    have h := hL.dist_le_mul (F y) (F z)
    rw [Real.dist_eq, Real.dist_eq] at h
    have hF : F y - F z = (y-z)/(4:ℝ)^b := by unfold F prefixMap; ring
    rw [hF, abs_div, abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^b)] at h
    have hd : |y-z| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1,hz.2], by linarith [hy.2,hz.1]⟩
    exact h.trans (mul_le_mul_of_nonneg_left (by
      simpa only [one_div] using div_le_div_of_nonneg_right hd (by positivity : 0 ≤ (4:ℝ)^b))
      (NNReal.coe_nonneg _))
  simpa using norm_integral_le_of_norm_le_const hfull

private theorem prefixMean_energy_error (b s i : ℕ) {t : ℝ} (ht : 0 ≤ t) {K : ℝ≥0}
    {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1) :
    |(∫ y, g (prefixMap b i t y) * Z s t y^2) - prefixMean b i t g * energy s t| ≤
      ((K:ℝ)*((4:ℝ)^b)⁻¹) * energy s t := by
  let F := prefixMap b i t
  let m := prefixMean b i t g
  let C := (K:ℝ) * ((4:ℝ)^b)⁻¹
  have hi : Integrable (fun y => g (F y) * Z s t y ^ 2) :=
    (integrable_Z_sq s t).bdd_mul (hL.continuous.measurable.comp
      (measurable_prefixMap b i t)).aestronglyMeasurable
      (Eventually.of_forall fun y => hb (F y))
  have hj : Integrable (fun y => m * Z s t y ^ 2) := (integrable_Z_sq _ _).const_mul m
  have he : (∫ y, g (F y) * Z s t y^2) - m * energy s t =
      ∫ y, (g (F y) - m) * Z s t y^2 := by
    simp_rw [sub_mul]
    rw [integral_sub hi hj, integral_const_mul]
    rfl
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  have hdiff : Integrable (fun y => (g (F y)-m) * Z s t y^2) := by
    simp only [sub_mul]
    exact hi.sub hj
  calc
    _ ≤ ∫ y, C * Z s t y^2 := by
      apply integral_mono hdiff.abs ((integrable_Z_sq _ _).const_mul C)
      intro y
      change |(g (F y)-m)*Z s t y^2| ≤ C * Z s t y^2
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Z s t y))]
      by_cases hZ : 0 < Z s t y
      · exact mul_le_mul_of_nonneg_right
          (prefixMean_variation b i ht hL hb (Z_pos_subset _ ht hZ)) (sq_nonneg _)
      · have hzero := le_antisymm (le_of_not_gt hZ) (Z_nonneg s t y)
        simp [hzero]
    _ = _ := integral_const_mul _ _

/-- Freezing each prefix at its own projected mean costs at most the
oscillation on that prefix times the residual unweighted energy. -/
theorem prefixDiagonal_freeze (b s : ℕ) {t : ℝ} (ht : 0 ≤ t) {K : ℝ≥0}
    {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1) :
    |prefixDiagonal b s t g - (∫ x, g x ∂projectionLaw t) * energy s t| ≤
      ((K:ℝ) * ((4:ℝ)^b)⁻¹) * energy s t := by
  let S := range (4^b)
  let d := ((4:ℝ)^b)⁻¹
  let f := fun i : ℕ => ∫ y, g (prefixMap b i t y) * Z s t y^2
  let h := fun i : ℕ => prefixMean b i t g * energy s t
  let C := ((K:ℝ) * d) * energy s t
  have he : prefixDiagonal b s t g - (∫ x, g x ∂projectionLaw t) * energy s t =
      d * ∑ i ∈ S, (f i-h i) := by
    rw [projectionLaw_integral_prefixMean b ht hL.continuous.measurable hb, prefixDiagonal,
      mul_assoc, Finset.sum_mul, Finset.sum_sub_distrib, mul_sub]
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ d by dsimp [d]; positivity)]
  calc
    _ ≤ d * ∑ i ∈ S, |f i-h i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (show 0 ≤ d by dsimp [d]; positivity)
    _ ≤ d * ∑ _i ∈ S, C := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => prefixMean_energy_error b s i ht hL hb)
      (show 0 ≤ d by dsimp [d]; positivity)
    _ = _ := by
      simp only [S, d, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [inv_mul_cancel_left₀ (by positivity : (4:ℝ)^b ≠ 0)]

/-- The increment of the long-common-prefix part, relative to an arbitrary
candidate density D. The only density error is that of the short increment. -/
theorem prefixDiagonal_increment (b s : ℕ) {t : ℝ} (ht : 0 ≤ t) (D : ℝ) {K : ℝ≥0}
    {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1) :
    |prefixDiagonal b (s+1) t g - prefixDiagonal b s t g -
      2*D*(∫ x, g x ∂projectionLaw t)| ≤
      ((K:ℝ)*((4:ℝ)^b)⁻¹) * (energy s t + energy (s+1) t) +
      2*|energyIncrement s t-D| := by
  let M := ∫ x, g x ∂projectionLaw t
  let A := prefixDiagonal b (s+1) t g - M*energy (s+1) t
  let B := prefixDiagonal b s t g - M*energy s t
  have hM : |M| ≤ 1 := by
    simpa [M] using (norm_integral_le_of_norm_le_const
      (μ := projectionLaw t) (f := g) (Eventually.of_forall hb))
  have he : prefixDiagonal b (s+1) t g - prefixDiagonal b s t g - 2*D*M =
      (A-B) + 2*(energyIncrement s t-D)*M := by
    unfold A B energyIncrement
    ring
  have hA := prefixDiagonal_freeze b (s+1) ht hL hb
  have hB := prefixDiagonal_freeze b s ht hL hb
  have hAB : |A-B| ≤ |A|+|B| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le A (-B)
  have herr : |2*(energyIncrement s t-D)*M| ≤ 2*|energyIncrement s t-D| := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by positivity) hM
  rw [he]
  refine (abs_add_le _ _).trans ?_
  change |A| ≤ _ at hA
  change |B| ≤ _ at hB
  linarith only [hAB,hA,hB,herr]

/-- The paper's localized-energy (3) in integer-scale notation. Here b=i−s,
and the weight has Lipschitz constant at most 4^(i−r), as in the local theorem. -/
theorem localized_energy_diagonal (i r s : ℕ) (hs : s ≤ r) (hr : r ≤ i)
    {t : ℝ} (ht : 0 ≤ t) (D : ℝ) {g : ℝ → ℝ}
    (hL : LipschitzWith ((4:ℝ≥0)^(i-r)) g) (hb : ∀ x, |g x| ≤ 1) :
    |prefixDiagonal (i-s) (s+1) t g - prefixDiagonal (i-s) s t g -
      2*D*(∫ x, g x ∂projectionLaw t)| ≤
      ((4:ℝ)^(r-s))⁻¹ * (energy s t+energy (s+1) t) + 2*|energyIncrement s t-D| := by
  have h := prefixDiagonal_increment (i-s) s ht D hL hb
  have hpow : (4:ℝ)^(i-r)*((4:ℝ)^(i-s))⁻¹ = ((4:ℝ)^(r-s))⁻¹ := by
    rw [show i-s = (i-r)+(r-s) by omega, pow_add, mul_inv]
    field_simp
  simpa only [NNReal.coe_pow, NNReal.coe_ofNat, hpow] using h

/-- Subtracting the distinct-prefix increment leaves exactly the
common-prefix part bounded above. -/
theorem localized_energy_increment_remainder (i r s : ℕ) (hs : s ≤ r) (hr : r ≤ i)
    {t : ℝ} (ht : 0 ≤ t) (D : ℝ) {g : ℝ → ℝ}
    (hL : LipschitzWith ((4:ℝ≥0)^(i-r)) g) (hb : ∀ x, |g x| ≤ 1) :
    |(delayEnergy (i+1) t g - delayEnergy i t g) -
      (prefixOffDiagonal (i-s) (s+1) t g - prefixOffDiagonal (i-s) s t g) -
      2*D*(∫ x, g x ∂projectionLaw t)| ≤
      ((4:ℝ)^(r-s))⁻¹ * (energy s t+energy (s+1) t) + 2*|energyIncrement s t-D| := by
  have h0 := delayEnergy_prefix_decomposition (i-s) s t hL.continuous.measurable hb
  have h1 := delayEnergy_prefix_decomposition (i-s) (s+1) t hL.continuous.measurable hb
  rw [show s+(i-s) = i by omega] at h0
  rw [show (s+1)+(i-s) = i+1 by omega] at h1
  rw [h0,h1]
  convert! localized_energy_diagonal i r s hs hr ht D hL hb using 1
  congr 1
  ring


end Favard
