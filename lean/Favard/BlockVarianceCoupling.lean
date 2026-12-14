import Favard.LocalDiagonal

/-! Coupling of actual projected mass and the finite level count densities. -/
noncomputable section
open MeasureTheory Set Finset Filter
open scoped NNReal
namespace Favard

private theorem coupled_sum_bound (b : ℕ) {f h : ℕ → ℝ} {B : ℝ}
    (hB : ∀ i ∈ range (4^b), |f i-h i| ≤ B) :
    |((4:ℝ)^b)⁻¹ * ∑ i ∈ range (4^b), f i - ((4:ℝ)^b)⁻¹ * ∑ i ∈ range (4^b), h i| ≤ B := by
  rw [← mul_sub, ← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((4:ℝ)^b)⁻¹)]
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hB)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  simp

def blockPrefixMidpoint (k : ℕ) (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  ((4:ℝ)^k)⁻¹ * ∑ i ∈ range (4^k), g (prefixMap k i t (1/2))

private theorem coupling_midpoint_oscillation (k i : ℕ) (t : ℝ) {K : ℝ≥0} {g : ℝ → ℝ}
    (hK : LipschitzWith K g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |g (prefixMap k i t y)-g (prefixMap k i t (1/2))| ≤ ((K:ℝ)/(4:ℝ)^k)/2 := by
  have h := hK.dist_le_mul (prefixMap k i t y) (prefixMap k i t (1/2))
  rw [Real.dist_eq,Real.dist_eq,show prefixMap k i t y-prefixMap k i t (1/2) =
    (y-1/2)/(4:ℝ)^k by unfold prefixMap; ring,abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)^k)] at h
  have hd : |y-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact h.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd (by positivity : 0≤(4:ℝ)^k))
    K.coe_nonneg).trans_eq (by ring))

/-- Projection probability agrees with the uniform prefix midpoint average up to half a prefix oscillation. -/
theorem blockProjection_midpoint {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {K : ℝ≥0} {g : ℝ → ℝ}
    (hK : LipschitzWith K g) (hb : ∀ y, |g y| ≤ 1) :
    |(∫ x, g x ∂projectionLaw t)-blockPrefixMidpoint k t g| ≤ ((K:ℝ)/(4:ℝ)^k)/2 := by
  rw [projectionLaw_integral_prefixMean k ht hK.continuous.measurable hb, blockPrefixMidpoint]
  apply coupled_sum_bound; intro i _
  let F := prefixMap k i t
  let c := g (F (1/2))
  have hi : Integrable (fun y => g (F y)) (projectionLaw t) :=
    Integrable.of_bound (hK.continuous.measurable.comp (measurable_prefixMap _ _ _)).aestronglyMeasurable 1
      (Eventually.of_forall (fun y => hb _))
  have he : prefixMean k i t g-c = ∫ y, g (F y)-c ∂projectionLaw t := by
    rw [integral_sub hi (integrable_const _),integral_const]; simp [prefixMean,F]
  change |prefixMean k i t g-c| ≤ _
  rw [he,← Real.norm_eq_abs]
  have hh : ∀ᵐ y ∂projectionLaw t, ‖g (F y)-c‖ ≤ ((K:ℝ)/(4:ℝ)^k)/2 := by
    filter_upwards [projectionLaw_ae_unit ht] with y hy
    exact coupling_midpoint_oscillation k i t hK hy
  simpa using norm_integral_le_of_norm_le_const hh

theorem blockDensity_midpoint {t : ℝ} (ht : 0 ≤ t) (k s : ℕ) {K : ℝ≥0} {g : ℝ → ℝ}
    (hK : LipschitzWith K g) {B : ℝ} (hb : ∀ y, |g y| ≤ B) :
    |(∫ x, g x*Z (s+k) t x)-blockPrefixMidpoint k t g| ≤ ((K:ℝ)/(4:ℝ)^k)/2 := by
  let S := range (4^k)
  let F (i : ℕ) (y : ℝ) := g (prefixMap k i t y)*Z s t y
  let p (i : ℕ) (x : ℝ) := (4:ℝ)^k*(x-prefixStart k i t)
  have hi (i) : Integrable (F i) := (integrable_Z _ _).bdd_mul
    (hK.continuous.measurable.comp (measurable_prefixMap _ _ _)).aestronglyMeasurable
    (Eventually.of_forall (fun y => hb _))
  have hg (i) (x : ℝ) : F i (p i x) = g x * Z s t (p i x) := by
    dsimp [F,p,prefixMap]
    rw [mul_div_cancel_left₀ _ (by positivity : (4:ℝ)^k ≠ 0),add_sub_cancel]
  have hbase (x : ℝ) : g x*Z (s+k) t x = ∑ i ∈ S, F i (p i x) := by
    simp only [hg,Z_prefix_expansion k s,copySum,mul_sum,S,p]
  have hchange (i : ℕ) : (∫ x, F i (p i x)) = ((4:ℝ)^k)⁻¹* ∫ y, F i y := by
    dsimp only [p]
    rw [integral_sub_right_eq_self (fun x : ℝ => F i ((4:ℝ)^k*x)), Measure.integral_comp_mul_left,abs_of_pos (by positivity),smul_eq_mul]
  simp_rw [hbase]
  rw [integral_finsetSum S (fun i _ => ((hi i).comp_mul_left' (R := (4:ℝ)^k) (by positivity)).comp_sub_right _)]
  change |(∑ i ∈ S, ∫ x, F i (p i x))-blockPrefixMidpoint k t g| ≤ _
  simp_rw [hchange]
  rw [← mul_sum,blockPrefixMidpoint]
  apply coupled_sum_bound
  intro i _
  let c := g (prefixMap k i t (1/2))
  let D := ((K:ℝ)/(4:ℝ)^k)/2
  have hdiff : Integrable (fun y => (g (prefixMap k i t y)-c)*Z s t y) := by
    simp_rw [sub_mul]
    exact (hi i).sub ((integrable_Z _ _).const_mul _)
  have he : (∫ y, F i y)-c = ∫ y, (g (prefixMap k i t y)-c)*Z s t y := by
    simp_rw [sub_mul]
    rw [integral_sub (hi i) ((integrable_Z _ _).const_mul _),integral_const_mul,integral_Z,mul_one]
  change |(∫ y, F i y)-c| ≤ D
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ y, D*Z s t y := by
      apply integral_mono hdiff.abs ((integrable_Z _ _).const_mul _)
      intro y
      change |(g (prefixMap k i t y)-c)*Z s t y| ≤ _
      rw [abs_mul,abs_of_nonneg (Z_nonneg _ _ _)]
      by_cases hpos : 0 < Z s t y
      · exact mul_le_mul_of_nonneg_right (coupling_midpoint_oscillation k i t hK (Z_pos_subset _ ht hpos)) hpos.le
      · simp [le_antisymm (le_of_not_gt hpos) (Z_nonneg _ _ _)]
    _ = _ := by rw [integral_const_mul,integral_Z,mul_one]

/-- True projected and finite density averages at common prefix depth k. -/
theorem blockProjection_coupling {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {K : ℝ≥0} {g : ℝ → ℝ}
    (hK : LipschitzWith K g) (hb : ∀ y, |g y| ≤ 1) :
    |(∫ x, g x ∂projectionLaw t) - ∫ x, g x * Z k t x| ≤ (K:ℝ)/(4:ℝ)^k := by
  have h₁ := blockProjection_midpoint ht k hK hb
  have h₂ := blockDensity_midpoint ht k 0 hK hb
  rw [Nat.zero_add,abs_sub_comm] at h₂
  exact (abs_sub_le _ (blockPrefixMidpoint k t g) _).trans (by linarith only [h₁,h₂])

/-- Any two finite suffix laws couple with the full single-prefix diameter. -/
theorem blockDensity_coupling {t : ℝ} (ht : 0 ≤ t) (k s v : ℕ) {K : ℝ≥0} {g : ℝ → ℝ}
    (hK : LipschitzWith K g) {B : ℝ} (hb : ∀ y, |g y| ≤ B) :
    |(∫ x, g x * Z (s+k) t x) - ∫ x, g x * Z (v+k) t x| ≤ (K:ℝ)/(4:ℝ)^k := by
  have h₁ := blockDensity_midpoint ht k s hK hb
  have h₂ := blockDensity_midpoint ht k v hK hb
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ (blockPrefixMidpoint k t g) _).trans (by linarith only [h₁,h₂])

end Favard
