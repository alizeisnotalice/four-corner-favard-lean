import Favard.SignedChangeLocalCount

/-! Positive intersection estimates for pairs of moving intervals.
The angular mass of each rectangle is bounded by the product of its widths. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

/-- A fixed bounding interval for one residual mark as the slope varies. -/
def rareBox (A e W p y : ℝ) := (Icc (A+e*p) (A+e*p+W)).indicator (fun _ => (1:ℝ)) y

/-- Angular majorant for the spatial intersection of two moving boxes. -/
def rarePairMajorant (A e W B f U : ℝ) : ℝ → ℝ :=
  (Icc ((A+B)/(4-e-f)) ((A+B+W+U)/(4-e-f))).indicator (fun _ => min W U)

theorem rarePairMajorant_integrable (A e W B f U : ℝ) : Integrable (rarePairMajorant A e W B f U) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

theorem rarePairMajorant_nonneg {W U : ℝ} (hW : 0 ≤ W) (hU : 0 ≤ U) (A e B f p : ℝ) :
    0 ≤ rarePairMajorant A e W B f U p := indicator_nonneg (fun _ _ => le_min hW hU) _

theorem rarePairMajorant_mass (A e W B f U : ℝ) (hc : 2 ≤ 4-e-f) (hW : 0 ≤ W) (hU : 0 ≤ U) :
    (∫ p, rarePairMajorant A e W B f U p) ≤ W*U := by
  have hh : (A+B)/(4-e-f) ≤ (A+B+W+U)/(4-e-f) := by exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  rw [rarePairMajorant, integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le hh,
    smul_eq_mul, ← sub_div]
  have he : A+B+W+U-(A+B) = W+U := by ring
  rw [he,div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left W U) hU
  have h2 := mul_le_mul_of_nonneg_left (min_le_right W U) hW
  have h3 := mul_le_mul_of_nonneg_left hc (mul_nonneg hW hU)
  linarith only [h1,h2,h3]

theorem rareBox_pair_bound (A e W B f U p : ℝ) (hc : 2 ≤ 4-e-f) (hW : 0 ≤ W) (hU : 0 ≤ U) :
    (∫ y : ℝ, rareBox A e W p y * rareBox B f U p (4*p-y)) ≤ rarePairMajorant A e W B f U p := by
  classical
  let q := A+e*p
  let r := B+f*p
  let L := max q (4*p-r-U)
  let R := min (q+W) (4*p-r)
  have he : (fun y => rareBox A e W p y * rareBox B f U p (4*p-y)) =
      (Icc L R).indicator (fun _ => (1:ℝ)) := by
    funext y
    have he' : y ∈ Icc L R ↔ y ∈ Icc q (q+W) ∧ 4*p-y ∈ Icc r (r+U) := by
      simp only [L,R,mem_Icc,max_le_iff,le_min_iff]
      constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> constructor <;> constructor <;> linarith
    change (Icc q (q+W)).indicator _ y * (Icc r (r+U)).indicator _ (4*p-y) = _
    simp only [Set.indicator,he',ite_and,ite_mul,one_mul,zero_mul]
  rw [he,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,smul_eq_mul,mul_one]
  have hl := le_max_left q (4*p-r-U)
  have hl' := le_max_right q (4*p-r-U)
  have hr := min_le_left (q+W) (4*p-r)
  have hr' := min_le_right (q+W) (4*p-r)
  change q ≤ L at hl
  change 4*p-r-U ≤ L at hl'
  change R ≤ q+W at hr
  change R ≤ 4*p-r at hr'
  by_cases h : L ≤ R
  · have hs : p ∈ Icc ((A+B)/(4-e-f)) ((A+B+W+U)/(4-e-f)) := by
      dsimp only [q,r] at hl hl' hr hr'
      exact ⟨(div_le_iff₀ (by linarith)).mpr (by linarith only [h,hl,hr']),
        (le_div_iff₀ (by linarith)).mpr (by linarith only [h,hl',hr])⟩
    rw [rarePairMajorant,indicator_of_mem hs,max_eq_left (sub_nonneg.mpr h)]
    exact le_min (by linarith only [hl,hr]) (by linarith only [hl',hr'])
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    exact rarePairMajorant_nonneg hW hU _ _ _ _ _

theorem rareBox_integrable (A e W p : ℝ) : Integrable (rareBox A e W p) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

theorem rareBox_pair_integrable (A e W B f U p : ℝ) :
    Integrable (fun y : ℝ => rareBox A e W p y * rareBox B f U p (4*p-y)) := by
  apply (rareBox_integrable A e W p).mul_bdd ((rareBox_integrable B f U p).comp_sub_left _).aestronglyMeasurable
    (c := 1)
  filter_upwards with x
  change ‖rareBox B f U p (4*p-x)‖ ≤ 1
  simp [rareBox,Set.indicator]; split <;> norm_num

end Favard
