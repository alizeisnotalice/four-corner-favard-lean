import Favard.InverseSlopeMap
import Favard.RelativeBins
import Favard.ExteriorSummabilityHistory

/-! The two descriptions of the past maximum agree pointwise. This identifies
the weighted normalized-coordinate inverse moment with the slope hypothesis. -/
noncomputable section
open Set Finset MeasureTheory
namespace Favard

theorem exteriorHistory_eq_trianglePrefixMax (m : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    exteriorHistory m t = trianglePrefixMax m (t/(1+t)) := by
  let z := t/(1+t)
  have hk (j : ℕ) (hj : j ≤ m) : energyIncrement j t ≤ trianglePrefixMax m z := by
    rw [energyIncrement_eq_triangleKernel j hl hu]
    exact (le_sup' (fun i => triangleKernel i z) (mem_range.mpr (Nat.lt_succ_iff.mpr hj))).trans
      (le_max_right _ _)
  have h₁ : 1 ≤ trianglePrefixMax m z := le_max_left _ _
  apply le_antisymm
  · have h (j : ℕ) (hj : j ≤ m) : exteriorHistory j t ≤ trianglePrefixMax m z := by
      induction j with
      | zero => exact max_le h₁ (hk 0 hj)
      | succ j ih => exact max_le (ih (by omega)) (hk (j+1) hj)
    exact h m le_rfl
  · refine max_le (exteriorHistory_one_le m t) (sup'_le _ _ fun j hj => ?_)
    rw [← energyIncrement_eq_triangleKernel j hl hu]
    exact exteriorHistory_dominates (Nat.lt_succ_iff.mp (mem_range.mp hj)) t

theorem exteriorT_eq_trianglePrefixRatio (m : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    exteriorT m t = trianglePrefixRatio m (t/(1+t)) := by
  rw [exteriorT, trianglePrefixRatio, exteriorHistory_eq_trianglePrefixMax m hl hu,
    energyIncrement_eq_triangleKernel m hl hu]

theorem exteriorInverseMomentInput_of_kernel {a b C : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1)
    (hC : 0 ≤ C)
    (hker : ∀ (m l v : ℕ), l ≤ m → v ≤ 2 →
      (∫ z in Icc (a/(1+a)) (b/(1+b)), trianglePrefixRatio m z ^ v *
        (triangleKernel m z / triangleKernel (m+l) z)^2) ≤
        C*exteriorRho^l * ∫ z in Icc (a/(1+a)) (b/(1+b)), trianglePrefixRatio m z ^ v) :
    exteriorInverseMomentInput a b (4*C) := by
  obtain ⟨ha',_,hb'⟩ := compact_slope_endpoints ha hab hb
  let J := Icc (a/(1+a)) (b/(1+b))
  have hp (n : ℕ) {z : ℝ} (hz : z ∈ J) : 0 < triangleKernel n z :=
    triangleKernel_pos_of_interior n ⟨ha'.le.trans hz.1,hz.2.trans hb'⟩
      (by linarith : 0 < 6*(a/(1+a))-2) (abs_movingStart_le_of_mem_Icc ⟨hz.1,hz.2.trans hb'⟩)
  intro m l v hl hv
  let W (z : ℝ) := trianglePrefixRatio m z ^ v
  let Q (z : ℝ) := (triangleKernel m z / triangleKernel (m+l) z)^2
  have hW : ContinuousOn W J := by
    apply ContinuousOn.pow
    apply ContinuousOn.div _ (continuous_triangleKernel _).continuousOn (fun z hz => (hp m hz).ne')
    exact (continuous_const.sup (Continuous.finset_sup'_apply _ fun i _ => continuous_triangleKernel i)).continuousOn
  have hQ : ContinuousOn Q J :=
    ((continuous_triangleKernel m).continuousOn.div (continuous_triangleKernel _).continuousOn
      (fun z hz => (hp _ hz).ne')).pow _
  have hW₀ (z) (hz : z ∈ J) : 0 ≤ W z :=
    pow_nonneg (div_nonneg (le_max_of_le_left zero_le_one) (hp _ hz).le) _
  have hQ₀ (z) : 0 ≤ Q z := sq_nonneg _
  have hleft := (compact_slope_integral_compare ha.le hab.le hb (hW.mul hQ)
    (fun z hz => mul_nonneg (hW₀ z hz) (hQ₀ z))).2
  have hright := (compact_slope_integral_compare ha.le hab.le hb hW hW₀).1
  have he (t) (ht : t ∈ Icc a b) : exteriorT m t ^ v = W (t/(1+t)) :=
    congrArg (fun x : ℝ => x^v) (exteriorT_eq_trianglePrefixRatio m (ha.le.trans ht.1) (ht.2.trans hb))
  have he' (t) (ht : t ∈ Icc a b) : exteriorQ m (m+l) t ^ 2 = Q (t/(1+t)) := by
    rw [exteriorQ, energyIncrement_eq_triangleKernel m (ha.le.trans ht.1) (ht.2.trans hb),
      energyIncrement_eq_triangleKernel (m+l) (ha.le.trans ht.1) (ht.2.trans hb)]
  rw [← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc (fun t ht => congrArg₂ (· * ·) (he t ht) (he' t ht)),
    setIntegral_congr_fun measurableSet_Icc he]
  calc
    _ ≤ 4*(∫ z in J, W z*Q z) := hleft
    _ ≤ 4*(C*exteriorRho^l * ∫ z in J, W z) :=
      mul_le_mul_of_nonneg_left (hker m l v hl hv) (by norm_num)
    _ ≤ 4*(C*exteriorRho^l * ∫ t in Icc a b, W (t/(1+t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hright (by positivity)) (by norm_num)
    _ = _ := by ring

end Favard
