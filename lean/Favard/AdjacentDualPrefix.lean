import Favard.CertifiedExtendedRegion

/-! Conditional extensions from the compact dual intervals immediately after 41/55. -/
noncomputable section
open MeasureTheory Set
namespace Favard

/-- The uniform frozen-tail estimate in the coordinate z = t / (1 + t). -/
def spatialInverseSquareBound (lo hi : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ Icc lo hi, ∀ n : ℕ,
      IntegrableOn (fun x => (frozenTail n z x)⁻¹^2) (Icc (-1+ε) (1-ε)) ∧
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail n z x)⁻¹^2) ≤ C * (2309/2000:ℝ)^n

theorem exteriorRateBound_of_spatialInverseSquareBound {a b lo hi : ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hlo : a/(1+a) = lo) (hhi : b/(1+b) = hi) (h : spatialInverseSquareBound lo hi) :
    exteriorRateBound a b := by
  apply exterior_rate_of_spatial_inverse ha hab hb
  intro ε hε
  obtain ⟨C,hC,hm⟩ := h hε.1 hε.2
  refine ⟨C,hC,?_⟩
  intro z hz n
  have hden : 0 < 1+b := by linarith
  have hz₁ : z < 1 := hz.2.trans_lt ((div_lt_iff₀ hden).mpr (by linarith))
  have hz' : z ∈ Icc lo hi := by rwa [hlo,hhi] at hz
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
    DualSpatial.transferProfile_eq_frozenTail n hz₁
  simpa only [hfun] using (hm z hz' n).2

private theorem unit_interval_cover (s k : ℕ) {x : ℝ} (hl : (s : ℝ) ≤ x)
    (hu : x ≤ (s : ℝ)+(k : ℝ)+1) :
    ∃ i : Fin (k+1), (s : ℝ)+(i.val : ℝ) ≤ x ∧ x ≤ (s : ℝ)+(i.val : ℝ)+1 := by
  induction k with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simpa using hl
    · simpa using hu
  | succ k ih =>
    by_cases hx : x ≤ (s : ℝ)+(k : ℝ)+1
    · obtain ⟨i,hi⟩ := ih hx
      exact ⟨i.castSucc,hi⟩
    · refine ⟨Fin.last (k+1), ?_, hu⟩
      change (s : ℝ)+((k+1 : ℕ) : ℝ) ≤ x
      push_cast
      linarith only [lt_of_not_ge hx]

/-- Consecutive unit-width rows on a common integer mesh cover their full closed interval. -/
theorem spatialInverseSquareBound_of_consecutive_rows {R s k : ℕ} (hR : 0 < R)
    (r : Fin (k+1) → DualRows.Template) (hc : ∀ i, DualRows.Checked (r i))
    (hs : ∀ i, (r i).R = R ∧ (r i).A = s+i.val ∧ (r i).B = s+i.val+1) :
    spatialInverseSquareBound ((s : ℝ)/(3*R)) (((s : ℝ)+k+1)/(3*R)) := by
  have hr : (0 : ℝ) < 3*(R : ℝ) := by positivity
  intro ε hε hε'
  apply DualRows.family r hc _ _ hε hε'
  intro z hz
  have hlo := (div_le_iff₀ hr).mp hz.1
  have hhi := (le_div_iff₀ hr).mp hz.2
  obtain ⟨i,hi⟩ := unit_interval_cover s k
    (show (s : ℝ) ≤ (R : ℝ)*(3*z) by linarith only [hlo])
    (show (R : ℝ)*(3*z) ≤ (s : ℝ)+k+1 by linarith only [hhi])
  obtain ⟨hRi,hAi,hBi⟩ := hs i
  refine ⟨i,?_⟩
  simpa only [Set.mem_Icc,hRi,hAi,hBi,Nat.cast_add,Nat.cast_one] using hi

def slopeOrderThrough (b : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    c * Real.log n ≤ (n : ℝ) * (∫ t in (1/2 : ℝ)..b, slopeLength n t) ∧
    (n : ℝ) * (∫ t in (1/2 : ℝ)..b, slopeLength n t) ≤ C * Real.log n

theorem slopeOrderThrough_append {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : slopeOrderThrough a) (he : exteriorRateBound a b) : slopeOrderThrough b := by
  obtain ⟨c,C,hc,hC,hu⟩ := h
  have hbase : exteriorIntervalOrder (1/2) a := ⟨C,hC,fun n hn => (hu n hn).2⟩
  obtain ⟨B,hB,hupper⟩ := exteriorIntervalOrder_append hbase (exteriorIntervalOrder_of_rate ha hab hb he)
  obtain ⟨L,hL,hlower⟩ := tiling_interval_lower (sub_pos.mpr (ha.trans_le hab))
  rw [show (1/2 : ℝ)+(b-1/2)=b by ring] at hlower
  exact ⟨L,B,hL,hB,fun n hn => ⟨hlower n hn,hupper n hn⟩⟩

theorem slopeOrderThrough_1231_1649
    (h : spatialInverseSquareBound (3690/8640) (3693/8640)) : slopeOrderThrough (1231/1649) :=
  slopeOrderThrough_append (a:=41/55) (by norm_num) (by norm_num) (by norm_num) extendedRegion_two_sided
    (exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h)

theorem slopeOrderThrough_7399_9881
    (h₁ : spatialInverseSquareBound (3690/8640) (3693/8640))
    (h₂ : spatialInverseSquareBound (7386/17280) (7399/17280)) : slopeOrderThrough (7399/9881) :=
  slopeOrderThrough_append (a:=1231/1649) (by norm_num) (by norm_num) (by norm_num) (slopeOrderThrough_1231_1649 h₁)
    (exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h₂)

theorem slopeOrderThrough_2467_3293
    (h₁ : spatialInverseSquareBound (3690/8640) (3693/8640))
    (h₂ : spatialInverseSquareBound (7386/17280) (7399/17280))
    (h₃ : spatialInverseSquareBound (14798/34560) (14802/34560)) : slopeOrderThrough (2467/3293) :=
  slopeOrderThrough_append (a:=7399/9881) (by norm_num) (by norm_num) (by norm_num) (slopeOrderThrough_7399_9881 h₁ h₂)
    (exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h₃)

end Favard
