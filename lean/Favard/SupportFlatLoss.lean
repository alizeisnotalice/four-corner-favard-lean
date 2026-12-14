import Favard.SupportFlatMesh

/-! A one-step support loss is confined to the overlap of the two middle branches. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

private def supportInd (n : ℕ) (t : ℝ) := (depthSupport n t).indicator (fun _ => (1:ℝ))

private theorem integrable_supportInd (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (supportInd n t) := (integrable_indicator_iff (depthSupport_measurable _ _)).mpr
      (integrableOn_const (depthSupport_lt_top _ ht).ne)

private theorem integral_supportInd (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : ℝ, supportInd n t x) = hit t n := by
  rw [supportInd,integral_indicator_const _ (depthSupport_measurable _ _), smul_eq_mul, mul_one,
    depthSupport_length n ht]

theorem hit_drop_le_edge (n : ℕ) {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) :
    hit t n - hit t (n+1) ≤
      (1/4:ℝ) * volume.real (depthSupport n t ∩ Icc 0 (4*tilt t)) := by
  classical
  let p := tilt t
  let c := normShift t
  let b := 3-c
  have ht : 0 ≤ t := by linarith
  have hden : 0 < 1+t := by linarith
  have hp : 0 < p := div_pos (sub_pos.mpr hl) hden
  have hpu : p ≤ 1/4 := (div_le_iff₀ hden).mpr (by linarith)
  have hc : c = 1+2*p := by dsimp [c,p,normShift,tilt]; field_simp; ring
  let E := depthSupport n t ∩ Icc 0 (4*p)
  let g := E.indicator (fun _ => (1:ℝ))
  have hE : MeasurableSet E := (depthSupport_measurable _ _).inter measurableSet_Icc
  have hgi : Integrable g := (integrable_indicator_iff hE).mpr (integrableOn_const
    (lt_of_le_of_lt (measure_mono inter_subset_left) (depthSupport_lt_top n ht)).ne)
  have hg' : Integrable (fun x : ℝ => g (4*x-b)) := (hgi.comp_sub_right b).comp_mul_left' (by norm_num)
  have hG : (∫ x : ℝ, g (4*x-b)) = (1/4:ℝ)*volume.real E := by
    rw [Measure.integral_comp_mul_left (fun y => g (y-b)) 4, integral_sub_right_eq_self]
    simp only [g, integral_indicator_const _ hE, smul_eq_mul, mul_one]
    norm_num
  have hz (x : ℝ) (h : x ∈ depthSupport n t) : 0 ≤ x ∧ x ≤ 1 := Z_pos_subset n ht h
  have hPt (x : ℝ) : x ∈ depthSupport (n+1) t ↔ 4*x ∈ depthSupport n t ∨
      4*x-c ∈ depthSupport n t ∨ 4*x-b ∈ depthSupport n t ∨ 4*x-3 ∈ depthSupport n t := by
    change 0 < Z (n+1) t x ↔ _
    rw [Z_succ]
    change 0 < Z n t (4*x) + Z n t (4*x-c) + Z n t (4*x-b) + Z n t (4*x-3) ↔
      0 < Z n t (4*x) ∨ 0 < Z n t (4*x-c) ∨ 0 < Z n t (4*x-b) ∨ 0 < Z n t (4*x-3)
    have h0 := Z_nonneg n t (4*x)
    have h1 := Z_nonneg n t (4*x-c)
    have h2 := Z_nonneg n t (4*x-b)
    have h3 := Z_nonneg n t (4*x-3)
    grind
  have hpt (x : ℝ) : fourCopies t (supportInd n t) x ≤ supportInd (n+1) t x + g (4*x-b) := by
    have hh0 := hz (4*x)
    have hh1 := hz (4*x-c)
    have hh2 := hz (4*x-b)
    have hh3 := hz (4*x-3)
    change supportInd n t (4*x) + supportInd n t (4*x-c) + supportInd n t (4*x-b) +
      supportInd n t (4*x-3) ≤ supportInd (n+1) t x + g (4*x-b)
    simp only [supportInd, g, E, Set.indicator, mem_inter_iff, mem_Icc, hPt]
    have hb : b = 3-c := rfl
    split_ifs <;> grind
  have hh := integral_mono (integrable_fourCopies (integrable_supportInd n ht) t)
    ((integrable_supportInd (n+1) ht).add hg') hpt
  simp only [Pi.add_apply] at hh
  rw [integral_fourCopies (integrable_supportInd n ht), integral_supportInd n ht,
    integral_add (integrable_supportInd (n+1) ht) hg', integral_supportInd (n+1) ht, hG] at hh
  linarith only [hh]

theorem hit_drop_le_tilt (n : ℕ) {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) :
    hit t n - hit t (n+1) ≤ tilt t := by
  have hp : 0 ≤ tilt t := div_nonneg (sub_nonneg.mpr hl.le) (by linarith)
  have h := measureReal_mono (μ := volume) (inter_subset_right (s := depthSupport n t)
    (t := Icc (0:ℝ) (4*tilt t))) (measure_Icc_lt_top.ne)
  rw [Real.volume_real_Icc_of_le (by positivity), sub_zero] at h
  linarith only [h,hit_drop_le_edge n hl hu]

theorem hit_drop_le_prefix (r k : ℕ) {t : ℝ} (hl : 1/2 < t) (hu : t ≤ 1) :
    hit t (r+k) - hit t (r+k+1) ≤ (2*tilt t + ((4:ℝ)^k)⁻¹) * hit t r := by
  have hp : 0 ≤ tilt t := div_nonneg (sub_nonneg.mpr hl.le) (by linarith)
  have h := depthSupport_mesh r k (u:=0) (v:=4*tilt t) hl.le (by positivity)
  have h' := hit_drop_le_edge (r+k) hl hu
  have hP := hit_nonneg (by linarith : 0 ≤ t) r
  have hd : 0 ≤ ((4:ℝ)^k)⁻¹ := by positivity
  nlinarith only [h,h',mul_nonneg hp hP,mul_nonneg hd hP]

end Favard
