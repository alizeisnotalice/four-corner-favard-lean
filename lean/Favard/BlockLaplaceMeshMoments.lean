import Favard.BlockLaplaceMeshBudget
import Favard.SignedChangePhysicalBlock
import Favard.DelayError

/-! Geometric moments for the fixed logarithmic mesh. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

def logarithmicLaplaceLag (n : ℕ) (_a : ℝ) (i : ℕ) : ℕ :=
  (logarithmicLaplaceBlockMesh n).cut i - 2*delayDepth n

theorem blockLaplace_tilt_shell_upper {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) :
    (∫ t in (1/2+a)..(1/2+2*a), tilt t) ≤ 2*a^2 := by
  have hab : 1/2+a ≤ 1/2+2*a := by linarith
  have h : ContinuousOn tilt (Icc (1/2+a) (1/2+2*a)) :=
    (continuousOn_id.sub continuousOn_const).div (continuousOn_const.add continuousOn_id)
      (fun t ht => show 1+t ≠ 0 by linarith [ht.1])
  calc
    _ ≤ ∫ _t in (1/2+a)..(1/2+2*a), 2*a := by
      apply intervalIntegral.integral_mono_on hab (h.intervalIntegrable_of_Icc hab) intervalIntegrable_const
      intro t ht
      have ht₀ : 0 ≤ t := by linarith [ht.1]
      apply (div_le_iff₀ (show 0 < 1+t by linarith)).mpr
      nlinarith only [ht.2,mul_nonneg ha.le ht₀]
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

theorem blockLaplace_ordinary_step_shell_upper (u l : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8) :
    (∫ t in (1/2+a)..(1/2+2*a), blockJumpSquare (u+l) u t) ≤ 1900000004*(l:ℝ)*a^2 := by
  have h := physicalShell_changeBlock_moment_error u l ha ha'
  have h₁ := (le_abs_self _).trans h
  have h₂ := mul_le_mul_of_nonneg_left (blockLaplace_tilt_shell_upper ha (by linarith))
    (show 0 ≤ 2*(l:ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (show a^3 ≤ a^2 by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith) (sq_nonneg a))
    (show 0 ≤ 1900000000*(l:ℝ) by positivity)
  change (∫ t in (1/2+a)..(1/2+2*a), ∫ x, (Z (u+l) t x-Z u t x)^2) ≤ _
  nlinarith only [h₁,h₂,h₃]

theorem blockLaplace_energy_shell_upper (u n : ℕ) (hu : u ≤ n) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/4) (hna : 1 ≤ (n:ℝ)*a) :
    (∫ t in (1/2+a)..(1/2+2*a), energy u t) ≤ 1569*(n:ℝ)*a^2 := by
  have h := (div_le_iff₀ ha).mp (changeShell_energy_bound u ha ha')
  have hu' : (u:ℝ) ≤ n := by exact_mod_cast hu
  nlinarith only [h,mul_le_mul_of_nonneg_right hu' (sq_nonneg a),mul_le_mul_of_nonneg_right hna ha.le]

theorem blockLaplace_local_shell_upper (n u l d : ℕ) {C δ a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/4) (hu : u+l ≤ n) (hC : 0 ≤ C) (hδ : localScaleDecay d ≤ δ)
    (h : (∫ t in Ioc (1/2:ℝ) 1, blockLocalError u l d t) ≤ C*l*(u+l+1)*localScaleDecay d) :
    (∫ t in (1/2+a)..(1/2+2*a), blockLocalError u l d t) ≤ C*l*((n:ℝ)+1)*δ := by
  have hi : IntegrableOn (blockLocalError u l d) (Ioc (1/2:ℝ) 1) :=
    integrable_finsetSum _ (fun i _ => localErrorBudget_integrable (u+i) d)
  rw [intervalIntegral.integral_of_le (by linarith : 1/2+a ≤ 1/2+2*a)]
  have hs : Ioc (1/2+a) (1/2+2*a) ⊆ Ioc (1/2:ℝ) 1 := Ioc_subset_Ioc (by linarith) (by linarith)
  have hdec : 0 ≤ localScaleDecay d := by unfold localScaleDecay; positivity
  have hu' : (u:ℝ)+(l:ℝ) ≤ n := by exact_mod_cast hu
  calc
    _ ≤ ∫ t in Ioc (1/2:ℝ) 1, blockLocalError u l d t :=
      setIntegral_mono_set hi (ae_of_all _ (blockLocalError_nonneg u l d)) hs.eventuallySubset
    _ ≤ _ := h.trans (by gcongr)

end Favard
