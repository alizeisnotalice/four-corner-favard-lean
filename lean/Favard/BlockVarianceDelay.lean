import Favard.BlockVarianceWalls
import Favard.BlockVarianceCoupling
import Favard.LocalBudget
import Favard.LocalPointwise

/-! Uniform finite-block telescoping of the localized energy and its cutoff coupling. -/
noncomputable section
open MeasureTheory Set Finset Filter
open scoped NNReal
namespace Favard

def blockLocalError (u L d : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range L, localErrorBudget (u+i) d t

theorem blockLocalError_nonneg (u L d : ℕ) (t : ℝ) : 0 ≤ blockLocalError u L d t :=
  sum_nonneg fun _ _ => localErrorBudget_nonneg _ _ _

theorem blockLocalError_integral : ∃ C : ℝ, 0<C ∧ ∀ (u L d : ℕ), 16 ≤ d → d ≤ u →
    (∫ t in Set.Ioc (1/2:ℝ) 1, blockLocalError u L d t) ≤ C*L*(u+L+1)*localScaleDecay d := by
  obtain ⟨C,hC,h⟩ := localErrorBudget_integral
  refine ⟨C,hC, fun u L d hd hu => ?_⟩
  unfold blockLocalError
  rw [integral_finsetSum _ (fun i _ => localErrorBudget_integrable (u+i) d)]
  have hs (i) (hi : i∈range L) :
      (∫ t in Set.Ioc (1/2:ℝ) 1, localErrorBudget (u+i) d t) ≤ C*(u+L+1)*localScaleDecay d := by
    refine (h (i := u+i) (by omega) hd).trans ?_
    have hei : (i:ℝ) ≤ L := by exact_mod_cast (mem_range.mp hi).le
    have hdec : 0 ≤ localScaleDecay d := by unfold localScaleDecay; positivity
    push_cast
    gcongr
  refine (sum_le_sum hs).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul]; ring

theorem blockLocalized_telescope (u L d : ℕ) (hd : d ≤ u) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1)
    {g : ℝ → ℝ} (hL : LipschitzWith ((4:ℝ≥0)^(u-d)) g) (hb : ∀ x, |g x| ≤ 1) :
    |delayEnergy (u+L) t g-delayEnergy u t g-2*L*limitingRate t*(∫ x,g x ∂projectionLaw t)| ≤
      blockLocalError u L d t := by
  induction L with
  | zero => simp [blockLocalError]
  | succ L ih =>
    have hLip : LipschitzWith ((4:ℝ≥0)^(u+L-d)) g := hL.weaken
      (pow_le_pow_right₀ (by norm_num) (by omega))
    have hh := local_increment_pointwise (u+L) d (d/2) (d/8) (by omega) (by omega) (by omega)
      hl hu (limitingRate t) hLip hb
    change |_ - _ - _| ≤ localErrorBudget (u+L) d t at hh
    have he : delayEnergy (u+(L+1)) t g-delayEnergy u t g-2*((L+1:ℕ):ℝ)*limitingRate t*(∫ x,g x ∂projectionLaw t) =
        (delayEnergy (u+L) t g-delayEnergy u t g-2*L*limitingRate t*(∫ x,g x ∂projectionLaw t)) +
        (delayEnergy (u+L+1) t g-delayEnergy (u+L) t g-2*limitingRate t*(∫ x,g x ∂projectionLaw t)) := by
      rw [Nat.add_succ,Nat.cast_add_one]; ring
    rw [he,blockLocalError,sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add ih hh)

/-- The exact cutoff function in the variance proof. The delayed depth is u−2d. -/
def blockDelayedTest (u d : ℕ) (t q : ℝ) := blockWallTest (u-2*d) t ((4:ℝ≥0)^(u-d)) q

theorem blockDelayedTest_bounds (u d : ℕ) {t q : ℝ} (hq : 0 ≤ q) :
    (∀ x, blockDelayedTest u d t q x ∈ Set.Icc (0:ℝ) 1) ∧
    LipschitzWith ((4:ℝ≥0)^(u-d)) (blockDelayedTest u d t q) :=
  ⟨blockWallTest_mem _ _ _ hq, blockWallTest_lipschitz _ _ _ hq⟩

private theorem variance_scale (u d : ℕ) (hd : d ≤ u) : (4:ℝ)^(u-d)/(4:ℝ)^u = ((4:ℝ)^d)⁻¹ := by
  rw [show u=(u-d)+d by omega, Nat.add_sub_cancel, pow_add]
  field_simp

theorem blockDelayedTest_projection (u d : ℕ) (hd : d ≤ u) {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) :
    |(∫ x, blockDelayedTest u d t q x ∂projectionLaw t) -
      ∫ x, blockDelayedTest u d t q x * Z u t x| ≤ ((4:ℝ)^d)⁻¹ := by
  obtain ⟨hb,hL⟩ := blockDelayedTest_bounds u d (t := t) hq
  have h := blockProjection_coupling ht u hL (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2)
  simpa only [NNReal.coe_pow, NNReal.coe_ofNat, variance_scale u d hd] using h

theorem blockDelayedTest_density (u L d : ℕ) (hd : d ≤ u) {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    |∫ x, (blockDelayedTest u d t q x * Z (u-2*d) t x) * (Z (u+L) t x-Z u t x)| ≤
      q⁻¹*((4:ℝ)^d)⁻¹ := by
  let g (x : ℝ) := blockDelayedTest u d t q x * Z (u-2*d) t x
  have hLip := blockWallTest_mul_count_lipschitz (u-2*d) t ((4:ℝ≥0)^(u-d)) hq
  have hb (x : ℝ) : |g x| ≤ (4:ℝ)^(u-2*d) := by
    obtain ⟨h₀,h₁⟩ := (blockDelayedTest_bounds u d (t := t) hq.le).1 x
    dsimp [g]; rw [abs_of_nonneg (mul_nonneg h₀ (Z_nonneg _ _ _))]
    exact (mul_le_of_le_one_left (Z_nonneg _ _ _) h₁).trans (Z_le_pow _ _ _)
  have hi (j : ℕ) : Integrable (fun x => g x*Z j t x) :=
    (integrable_Z _ _).bdd_mul hLip.continuous.measurable.aestronglyMeasurable (Eventually.of_forall hb)
  have h := blockDensity_coupling ht u L 0 hLip hb
  rw [Nat.zero_add,Nat.add_comm L u] at h
  change |∫ x, g x*(Z (u+L) t x-Z u t x)| ≤ _
  simp_rw [mul_sub]
  rw [integral_sub (hi _) (hi _)]
  refine h.trans_eq ?_
  simp only [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,Real.coe_toNNReal _ (inv_nonneg.mpr hq.le)]
  rw [mul_comm, mul_div_assoc, variance_scale u d hd]

end Favard
