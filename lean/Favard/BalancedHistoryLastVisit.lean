import Favard.BalancedHistoryFlatCompare

/-! The last-interior-visit geometry for the actual balanced digit shifts. -/
noncomputable section
open Set
namespace Favard.BalancedSchedule

theorem tiltShift_abs_le {u : ℝ} (hu : u ∈ Icc (1:ℝ) 2) (i j : Fin 3) :
    |tiltShift u i j| ≤ 3 := by
  obtain ⟨h₀,h₁⟩ := hu
  apply abs_le.mpr
  fin_cases i <;> fin_cases j <;> norm_num [tiltShift,transferStep] <;>
    constructor <;> linarith only [h₀,h₁]

theorem active_before_digit {u x : ℝ} (hu : u ∈ Icc (1:ℝ) 2)
    (i j : Fin 3) (h : |4*x+tiltShift u i j| < 1) : |x| < 1 := by
  have hs := abs_le.mp (tiltShift_abs_le hu i j)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  apply abs_lt.mpr
  constructor <;> linarith only [hs.1,hs.2,h₁,h₂]

/-- Once the path is beyond the positive interior band, survival forces the
negative extreme digit and preserves the sign. -/
theorem active_positive_extreme {u x : ℝ} (hu : u ∈ Icc (1:ℝ) 2)
    (hx : 3/4 < x) (i j : Fin 3) (h : |4*x+tiltShift u i j| < 1) :
    i = 0 ∧ j = 0 ∧ 4*x+tiltShift u i j ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := hu
  have h' := (abs_lt.mp h).2
  fin_cases i <;> fin_cases j <;>
    norm_num [tiltShift,transferStep,mem_Ioo] at h' ⊢
  · exact ⟨by linarith only [hx], h'⟩
  all_goals linarith only [h₀,h₁,hx,h']

/-- Once the path is beyond the negative interior band, survival forces the
positive extreme digit and preserves the sign. -/
theorem active_negative_extreme {u x : ℝ} (hu : u ∈ Icc (1:ℝ) 2)
    (hx : x < -3/4) (i j : Fin 3) (h : |4*x+tiltShift u i j| < 1) :
    i = 2 ∧ j = 2 ∧ 4*x+tiltShift u i j ∈ Ioo (-1:ℝ) 0 := by
  obtain ⟨h₀,h₁⟩ := hu
  have h' := (abs_lt.mp h).1
  fin_cases i <;> fin_cases j <;>
    norm_num [tiltShift,transferStep,mem_Ioo] at h' ⊢
  all_goals
    first
    | exact ⟨h', by linarith only [hx]⟩
    | linarith only [h₀,h₁,hx,h']

theorem tilt_extreme_ratio (eta : ℝ) (h : ℤ) :
    (4*tiltMass h 2 2)/flatLowerWeight eta h = Real.exp eta/2 := by
  have hZ : 0 < tiltZ h := tiltZ_pos _
  have hA : 0 < (1/2:ℝ)^((h:ℝ)/192) := by positivity
  unfold tiltMass tiltWeight flatLowerWeight flatRatio
  norm_num [baseMass,tiltFactor]
  rw [Real.exp_neg]
  field_simp [hZ.ne',hA.ne',(Real.exp_pos eta).ne']
  ring

end Favard.BalancedSchedule
