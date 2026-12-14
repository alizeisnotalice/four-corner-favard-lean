import Favard.SupportStep
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Endpoint cutoffs and the two actual weighted tests in the delayed variance law. -/
noncomputable section
open MeasureTheory Set Metric Finset Filter
open scoped NNReal
namespace Favard

def blockWalls (j : ℕ) (t : ℝ) : Finset ℝ :=
  SupportWalls.walls (range (4^j)) (fun i => prefixStart j i t)
    (fun i => prefixStart j i t+((4:ℝ)^j)⁻¹)

theorem blockWalls_left {j i : ℕ} (hi : i ∈ range (4^j)) (t : ℝ) : prefixStart j i t ∈ blockWalls j t :=
  mem_union_left _ (mem_image_of_mem _ hi)

theorem blockWalls_right {j i : ℕ} (hi : i ∈ range (4^j)) (t : ℝ) :
    prefixStart j i t+((4:ℝ)^j)⁻¹ ∈ blockWalls j t :=
  mem_union_right _ (mem_image_of_mem _ hi)

theorem blockWalls_card (j : ℕ) (t : ℝ) : (blockWalls j t).card ≤ 2*4^j := by
  unfold blockWalls SupportWalls.walls
  refine (Finset.card_union_le _ _).trans ?_
  have h₁ := Finset.card_image_le (s := range (4^j)) (f := fun i => prefixStart j i t)
  have h₂ := Finset.card_image_le (s := range (4^j)) (f := fun i => prefixStart j i t+((4:ℝ)^j)⁻¹)
  simpa only [card_range,two_mul] using add_le_add h₁ h₂

theorem blockWalls_between (j : ℕ) (t : ℝ) {x y : ℝ} (hxy : x ≤ y) (hZ : Z j t x ≠ Z j t y) :
    ∃ w ∈ blockWalls j t, w ∈ Set.Icc x y := by
  classical
  by_contra! h
  apply hZ
  rw [← supportCount_cast,← supportCount_cast]
  congr 1
  unfold supportCount
  apply sum_congr rfl
  intro i hi
  have he : x ∈ wordHull j i t ↔ y ∈ wordHull j i t := by
    constructor
    · intro hx
      refine ⟨hx.1.trans hxy,?_⟩
      by_contra! hy
      exact h _ (blockWalls_right hi t) ⟨hx.2, hy.le⟩
    · intro hy
      refine ⟨?_,hxy.trans hy.2⟩
      by_contra! hx
      exact h _ (blockWalls_left hi t) ⟨hx.le,hy.1⟩
  by_cases hx : x ∈ wordHull j i t
  · simp [hx,he.mp hx]
  · simp [hx,mt he.mpr hx]

/-- The actual minimum of one and the scaled distance to the level-j endpoints. -/
def blockWallCut (j : ℕ) (t : ℝ) (A : ℝ≥0) (x : ℝ) : ℝ :=
  min (A * infDist x (blockWalls j t : Set ℝ)) 1

theorem blockWallCut_mem (j : ℕ) (t : ℝ) (A : ℝ≥0) (x : ℝ) :
    blockWallCut j t A x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (mul_nonneg A.coe_nonneg infDist_nonneg) zero_le_one,min_le_right _ _⟩

theorem blockWallCut_lipschitz (j : ℕ) (t : ℝ) (A : ℝ≥0) : LipschitzWith A (blockWallCut j t A) := by
  have h : LipschitzWith A (fun x : ℝ => (A:ℝ)*infDist x (blockWalls j t : Set ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := (lipschitz_infDist_pt (blockWalls j t : Set ℝ)).dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hh
    simp only [Real.dist_eq, ← mul_sub,abs_mul,abs_of_nonneg A.coe_nonneg]
    exact mul_le_mul_of_nonneg_left hh A.coe_nonneg
  exact h.min_const 1

theorem blockWallCut_le_dist {j : ℕ} {t w : ℝ} (hw : w ∈ blockWalls j t) (A : ℝ≥0) (x : ℝ) :
    blockWallCut j t A x ≤ (A:ℝ)*|x-w| :=
  (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.dist_eq] using (infDist_le_dist_of_mem (x := x) hw)) A.coe_nonneg)

/-- Multiplication by the wall cutoff keeps the sharp Lipschitz constant of
any nonnegative bounded function of the step count, even at coincident walls. -/
theorem blockWallCut_weight_lipschitz (j : ℕ) (t : ℝ) (A M : ℝ≥0) (f : ℝ → ℝ)
    (hcap : ∀ u, 0 ≤ u → f u ∈ Set.Icc 0 (M:ℝ)) :
    LipschitzWith (A*M) (fun x => blockWallCut j t A x * f (Z j t x)) := by
  have h (x y : ℝ) (hxy : x ≤ y) :
      |blockWallCut j t A x*f (Z j t x)-blockWallCut j t A y*f (Z j t y)| ≤ ((A:ℝ)*M)*|x-y| := by
    obtain ⟨hx₀,hx₁⟩ := hcap _ (Z_nonneg j t x)
    obtain ⟨hy₀,hy₁⟩ := hcap _ (Z_nonneg j t y)
    by_cases he : Z j t x = Z j t y
    · rw [he,← sub_mul,abs_mul,abs_of_nonneg hy₀]
      have hc := (blockWallCut_lipschitz j t A).dist_le_mul x y
      rw [Real.dist_eq,Real.dist_eq] at hc
      exact (mul_le_mul hc hy₁ hy₀ (by positivity)).trans_eq (by ring)
    · obtain ⟨w,hw,hxw,hwy⟩ := blockWalls_between j t hxy he
      have hX := blockWallCut_le_dist hw A x
      have hY := blockWallCut_le_dist hw A y
      rw [abs_of_nonpos (sub_nonpos.mpr hxw)] at hX
      rw [abs_of_nonneg (sub_nonneg.mpr hwy)] at hY
      have hdx : blockWallCut j t A x ≤ (A:ℝ)*(y-x) := hX.trans
        (mul_le_mul_of_nonneg_left (by linarith) A.coe_nonneg)
      have hdy : blockWallCut j t A y ≤ (A:ℝ)*(y-x) := hY.trans
        (mul_le_mul_of_nonneg_left (by linarith) A.coe_nonneg)
      have h₁ := mul_le_mul hdx hx₁ hx₀ (mul_nonneg A.coe_nonneg (sub_nonneg.mpr hxy))
      have h₂ := mul_le_mul hdy hy₁ hy₀ (mul_nonneg A.coe_nonneg (sub_nonneg.mpr hxy))
      have h₃ := mul_nonneg (blockWallCut_mem j t A x).1 hx₀
      have h₄ := mul_nonneg (blockWallCut_mem j t A y).1 hy₀
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      exact abs_le.mpr ⟨by linarith only [h₂,h₃],by linarith only [h₁,h₄]⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_mul]
  rcases le_total x y with hxy|hyx
  · exact h x y hxy
  · simpa only [abs_sub_comm] using h y x hyx

def blockWallTest (j : ℕ) (t : ℝ) (A : ℝ≥0) (q x : ℝ) : ℝ :=
  blockWallCut j t A x * Real.exp (-q*Z j t x)

theorem blockWallTest_mem (j : ℕ) (t : ℝ) (A : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    blockWallTest j t A q x ∈ Set.Icc (0:ℝ) 1 := by
  have h₁ : Real.exp (-q*Z j t x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hq (Z_nonneg j t x)])
  exact ⟨mul_nonneg (blockWallCut_mem _ _ _ _).1 (Real.exp_pos _).le, (mul_le_mul (blockWallCut_mem j t A x).2 h₁ (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)⟩

theorem blockWallTest_lipschitz (j : ℕ) (t : ℝ) (A : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    LipschitzWith A (blockWallTest j t A q) := by
  change LipschitzWith A (fun x => blockWallCut j t A x * Real.exp (-q*Z j t x))
  simpa only [mul_one] using blockWallCut_weight_lipschitz j t A 1 (fun u => Real.exp (-q*u))
    (fun u hu => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hq hu])⟩)

theorem blockWallTest_mul_count_lipschitz (j : ℕ) (t : ℝ) (A : ℝ≥0) {q : ℝ} (hq : 0<q) :
    LipschitzWith (A*Real.toNNReal q⁻¹) (fun x => blockWallTest j t A q x * Z j t x) := by
  have h := blockWallCut_weight_lipschitz j t A (Real.toNNReal q⁻¹) (fun u => Real.exp (-q*u)*u) (by
    intro u hu
    refine ⟨mul_nonneg (Real.exp_pos _).le hu,?_⟩
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hq.le),neg_mul,Real.exp_neg,← div_eq_inv_mul,
      div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div, le_div_iff₀ hq]
    linarith [Real.add_one_le_exp (q*u)])
  simpa only [blockWallTest, mul_assoc] using h


/-- Measure of the discarded wall neighborhood, over the entire real line. -/
theorem blockWallCut_measure (j : ℕ) (t : ℝ) (A : ℝ≥0) (hA : 0 < A) :
    volume {x | blockWallCut j t A x < 1} ≠ ⊤ ∧
    volume.real {x | blockWallCut j t A x < 1} ≤ 4*(4:ℝ)^j/(A:ℝ) := by
  classical
  let W := blockWalls j t
  let B (w : ℝ) := Set.Icc (w-(A:ℝ)⁻¹) (w+(A:ℝ)⁻¹)
  have hA' : (0:ℝ) < A := hA
  have hnon : (W : Set ℝ).Nonempty :=
    ⟨_, blockWalls_left (mem_range.mpr (by positivity : 0 < 4^j)) t⟩
  have hs : {x | blockWallCut j t A x < 1} ⊆ ⋃ w ∈ W, B w := by
    intro x hx
    have hlt : infDist x (W : Set ℝ) < (A:ℝ)⁻¹ := by
      change min ((A:ℝ)*infDist x (W:Set ℝ)) 1 < 1 at hx
      have hh := (min_lt_iff.mp hx).resolve_right (lt_irrefl _)
      rw [← one_div,lt_div_iff₀ hA']
      linarith only [hh]
    obtain ⟨w,hw,hw'⟩ := (infDist_lt_iff hnon).mp hlt
    rw [Real.dist_eq, abs_lt] at hw'
    exact mem_iUnion₂.mpr ⟨w,hw,⟨by linarith [hw'.1],by linarith [hw'.2]⟩⟩
  have hv (w : ℝ) : volume.real (B w) = 2/(A:ℝ) := by
    rw [Real.volume_real_Icc_of_le (by have := (inv_pos.mpr hA'); linarith)]; ring
  have hc : (W.card : ℝ) ≤ 2*(4:ℝ)^j := by exact_mod_cast blockWalls_card j t
  have hfin : volume (⋃ w ∈ W, B w) ≠ ⊤ := measure_biUnion_ne_top W.finite_toSet fun _ _ => measure_Icc_lt_top.ne
  refine ⟨ne_top_of_le_ne_top hfin (measure_mono hs), ?_⟩
  calc
    _ ≤ _ := measureReal_mono hs hfin
    _ ≤ ∑ w ∈ W, volume.real (B w) := measureReal_biUnion_finset_le _ _
    _ = (W.card:ℝ)*(2/(A:ℝ)) := by simp only [hv,sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2/(A:ℝ))).trans_eq (by ring)

theorem blockWallCut_volume (j : ℕ) (t : ℝ) (A : ℝ≥0) (hA : 0 < A) :
    volume.real {x | blockWallCut j t A x < 1} ≤ 4*(4:ℝ)^j/(A:ℝ) :=
  (blockWallCut_measure j t A hA).2

end Favard
