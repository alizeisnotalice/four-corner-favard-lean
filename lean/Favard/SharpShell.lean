import Favard.Stopping
import Favard.Tiles
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! From the normalized support recovery to the geometric shell coefficient
in coefficient (4). The interval has width a, and normalized spatial hits
must be multiplied by 1+t to return to projection length. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace Favard

def shellRecoveryError (n : ℕ) (a : ℝ) : ℝ :=
  (∫ t in (1/2+a)..(1/2+2*a), |(n:ℝ) * tilt t * hit t n - 1|) / a

/-- Uniform convergence of the normalized L¹ error in the power window,
at the dyadic widths used in the definition of mainShellLimit. -/
def normalizedShellRecovery : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)^(-1+γ) ≤ radius (k+1) →
      radius (k+1) ≤ (n:ℝ)^(-γ) → shellRecoveryError n (radius (k+1)) ≤ ε

private theorem geometric_integral {a : ℝ} (ha : 0 < a) :
    (∫ t in (1/2+a)..(1/2+2*a), 9/4 * (1/(t-1/2))) = 9/4 * Real.log 2 := by
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => 1 / x)
    (a := 1/2+a) (b := 1/2+2*a) (1/2)
  rw [h, show (1/2+a-1/2:ℝ) = a by ring, show (1/2+2*a-1/2:ℝ) = 2*a by ring,
    integral_one_div_of_pos ha (by positivity), mul_div_cancel_right₀ _ ha.ne']

private theorem shell_pointwise (n : ℕ) {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (ht : t ∈ Icc (1/2+a) (1/2+2*a)) :
    |(n:ℝ) * slopeLength n t - 9/4 * (1/(t-1/2))| ≤
      4/a * |(n:ℝ)*tilt t*hit t n - 1| + 4 := by
  have hx : 0 < t-1/2 := by linarith [ht.1]
  have hd : 0 < 1+t := by linarith
  have h1 : 0 ≤ 1-t := by linarith [ht.2]
  have h3 : 0 ≤ 3+t := by linarith
  have hnum : (1+t)^2 ≤ 4 := by nlinarith only [mul_nonneg h1 h3]
  have hw : (1+t)^2/(t-1/2) ≤ 4/a := (div_le_div_iff₀ hx ha).mpr <|
    (mul_le_mul_of_nonneg_right hnum ha.le).trans
      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by norm_num))
  have hid : (n:ℝ) * slopeLength n t - 9/4 * (1/(t-1/2)) =
      (1+t)^2/(t-1/2) * ((n:ℝ)*tilt t*hit t n-1) + (3+(t-1/2)) := by
    unfold tilt hit
    generalize he : (t-1/2 : ℝ) = u at hx ⊢
    field_simp [hd.ne', hx.ne']
    rw [← he]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hx.le),
    abs_of_nonneg (show 0 ≤ 3+(t-1/2) by linarith)]
  exact add_le_add (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) (by linarith [ht.2])

/-- At each width at most 1/4 the geometric error is at most four times the
width plus four times the normalized L¹ error. -/
theorem shell_recovery_bound (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) :
    |(n:ℝ) * (∫ t in (1/2+a)..(1/2+2*a), slopeLength n t) - 9/4 * Real.log 2| ≤
      4 * shellRecoveryError n a + 4*a := by
  let l := 1/2+a
  let u := 1/2+2*a
  have hlu : l ≤ u := by dsimp [l,u]; linarith
  have hx (t : ℝ) (ht : t ∈ Icc l u) : 0 < t-1/2 := by
    have := ht.1; dsimp [l] at this; linarith
  have hd (t : ℝ) (ht : t ∈ Icc l u) : 1+t ≠ 0 := by linarith [hx t ht]
  have hC : ContinuousOn (fun t => |(n:ℝ)*tilt t*hit t n - 1|) (Icc l u) :=
    (((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.add continuousOn_id) hd)).mul
      ((continuous_slopeLength n).continuousOn.div (continuousOn_const.add continuousOn_id)
        hd)).sub continuousOn_const).abs
  have hK : ContinuousOn (fun t => (9:ℝ)/4 * (1/(t-1/2))) (Icc l u) :=
    continuousOn_const.mul (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => (hx t ht).ne'))
  have hf : ContinuousOn (fun t => (n:ℝ)*slopeLength n t) (Icc l u) :=
    continuousOn_const.mul (continuous_slopeLength n).continuousOn
  have hi := hC.intervalIntegrable_of_Icc (μ := volume) hlu
  change |(n:ℝ) * (∫ t in l..u, slopeLength n t) - 9/4 * Real.log 2| ≤ _
  rw [← geometric_integral ha, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hlu)
        (hK.intervalIntegrable_of_Icc hlu)]
  refine (intervalIntegral.abs_integral_le_integral_abs hlu).trans ?_
  calc
    _ ≤ ∫ t in l..u, 4/a * |(n:ℝ)*tilt t*hit t n-1|+4 := by
      apply intervalIntegral.integral_mono_on hlu ((hf.sub hK).abs.intervalIntegrable_of_Icc hlu)
        ((hi.const_mul _).add intervalIntegrable_const)
      exact fun t ht => shell_pointwise n ha ha' ht
    _ = _ := by
      rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [l,u,shellRecoveryError]
      ring

theorem mainShellLimit_of_normalizedShellRecovery
    (h : normalizedShellRecovery) : mainShellLimit := by
  intro ε hε γ hγ hγ'
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(-γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [h (ε/8) (by positivity) γ hγ hγ',
    hlim.eventually_lt_const (show (0:ℝ) < ε/8 by positivity)] with n hn hsmall
  intro k hl hu
  have hr : radius k ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  have hhalf : radius (k+1) = radius k * (1/2) := by unfold radius; rw [pow_succ _ (k+1)]
  have hbound := shell_recovery_bound n (a := radius (k+1)) (by unfold radius; positivity)
    (by linarith)
  rw [show 2 * radius (k+1) = radius k by linarith] at hbound
  exact hbound.trans (by linarith [hn k hl hu, hu.trans hsmall.le])

end Favard
