import Favard.Basic

/-! The elementary unit-interval Sobolev bound used for suprema of finite
Fourier polynomials in angle-density (5). -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

def unitSquareMax (f : ℝ → ℂ) (a : ℝ) : ℝ :=
  sSup ((fun s => ‖f s‖^2) '' Icc a (a+1))

theorem unitSquareMax_mono {f g : ℝ → ℂ} (a : ℝ) (hg : Continuous g)
    (h : ∀ s ∈ Icc a (a+1), ‖f s‖ ≤ ‖g s‖) : unitSquareMax f a ≤ unitSquareMax g a := by
  apply csSup_le ((nonempty_Icc.mpr (by linarith : a ≤ a+1)).image _)
  rintro _ ⟨s,hs,rfl⟩
  refine (pow_le_pow_left₀ (norm_nonneg _) (h s hs) 2).trans ?_
  exact le_csSup (isCompact_Icc.bddAbove_image (hg.norm.pow 2).continuousOn) ⟨s,hs,rfl⟩

private theorem unit_mean_square (g : ℝ → ℝ) (hg : Continuous g) (a : ℝ) :
    (∫ s in a..a+1, g s)^2 ≤ ∫ s in a..a+1, (g s)^2 := by
  let c := ∫ s in a..a+1, g s
  have h := intervalIntegral.integral_mono_on (show a ≤ a+1 by linarith)
    (((hg.intervalIntegrable (μ := volume) a (a+1)).const_mul (2*c)).sub
      (intervalIntegrable_const (c := c^2)))
    ((hg.pow 2).intervalIntegrable a (a+1)) (fun s _ => show 2*c*g s - c^2 ≤ (g s)^2 by
      nlinarith only [sq_nonneg (g s-c)])
  rw [intervalIntegral.integral_sub ((hg.intervalIntegrable a (a+1)).const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at h
  change c^2 ≤ _
  calc
    c^2 = 2*c*c - (a+1-a)*c^2 := by ring
    _ ≤ _ := by simpa only [Pi.pow_apply] using h

theorem unitSquareMax_le_integral (f : ℝ → ℂ) (hf : Differentiable ℝ f)
    (hd : Continuous (deriv f)) (a : ℝ) :
    unitSquareMax f a ≤ 2 * ((∫ s in a..(a+1), ‖f s‖^2) +
      (∫ s in a..(a+1), ‖deriv f s‖^2)) := by
  have ha : a ≤ a+1 := by linarith
  let d := ∫ s in a..a+1, ‖deriv f s‖
  have diff_bound {x y : ℝ} (hx : x ∈ Icc a (a+1)) (hy : y ∈ Icc a (a+1))
      (hxy : x ≤ y) : ‖f y - f x‖ ≤ d := by
    rw [← intervalIntegral.integral_deriv_eq_sub (fun s _ => hf s) (hd.intervalIntegrable x y)]
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
    exact intervalIntegral.integral_mono_interval hx.1 hxy hy.2
      (Eventually.of_forall fun s => norm_nonneg _) (hd.norm.intervalIntegrable a (a+1))
  apply csSup_le ((nonempty_Icc.mpr ha).image _)
  rintro _ ⟨y,hy,rfl⟩
  have hpt (x : ℝ) (hx : x ∈ Icc a (a+1)) : ‖f y‖ ≤ ‖f x‖+d := by
    have hdiff : ‖f y - f x‖ ≤ d := by
      rcases le_total x y with h | h
      · exact diff_bound hx hy h
      · rw [norm_sub_rev]
        exact diff_bound hy hx h
    have htri := norm_add_le (f y-f x) (f x)
    rw [sub_add_cancel] at htri
    linarith
  have hmean := intervalIntegral.integral_mono_on ha (intervalIntegrable_const (c := ‖f y‖))
    ((hf.continuous.norm.intervalIntegrable (μ := volume) a (a+1)).add
      (intervalIntegrable_const (c := d))) hpt
  rw [intervalIntegral.integral_add (hf.continuous.norm.intervalIntegrable a (a+1))
    intervalIntegrable_const, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, show a+1-a = 1 by ring, one_mul, one_mul] at hmean
  have hsum := pow_le_pow_left₀ (norm_nonneg _) hmean 2
  have hv := unit_mean_square (fun s => ‖f s‖) hf.continuous.norm a
  have hw := unit_mean_square (fun s => ‖deriv f s‖) hd.norm a
  change d^2 ≤ _ at hw
  nlinarith only [hsum, hv, hw, sq_nonneg ((∫ s in a..a+1, ‖f s‖)-d)]

end Favard
