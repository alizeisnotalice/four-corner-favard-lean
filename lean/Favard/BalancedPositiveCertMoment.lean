import Favard.BalancedPositiveCertProfiles
import Favard.TiltedPositive
import Favard.TiltedPositiveLaws

/-! A coarse checked row gives a uniform spatial moment for the actual balanced law. -/
noncomputable section
open Set Filter MeasureTheory
namespace Favard.BalancedPositiveCert

theorem moment_of_checks {r : Witness} (h : ℤ) (ok : Checks r)
    (hp : ProbabilityBounds r.env.p (fun d : Digit => TiltedPositive.balancedProb h d))
    (hord : ∀ i ≤ mesh, 1 ≤ r.env.ord.get i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u h)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^(r.exponent+1)) ∧
        (∫ x, (f x)^(r.exponent+1)) ≤ C * ((r.rho:ℝ)/unit)^b := by
  let p : Digit → ℝ := fun d => TiltedPositive.balancedProb h d
  obtain ⟨G,hG⟩ := r.env.profile_bdd
  have hG₀ : 0 ≤ G := (r.env.profile_nonneg 0).trans (hG 0)
  have hV : TiltedPositive.Weight r.stepWeight :=
    ⟨r.stepWeight_measurable, r.stepWeight_nonneg, _, r.stepWeight_bdd⟩
  have hg : TiltedPositive.Profile r.env.profile :=
    ⟨⟨r.env.profile_measurable, r.env.profile_nonneg, G, hG⟩, fun _ hx => r.env.profile_vanish hx⟩
  let C := ((G^r.exponent)/(1:ℝ)) * TiltedPositive.J r.exponent r.stepWeight r.env.profile TiltedPositive.one
  refine ⟨max C 0, le_max_right _ _, fun u hu b => ?_⟩
  have hU : (R:ℝ)*u ∈ Icc 5759 5760 := by
    constructor <;> norm_num [R] <;> linarith only [hu.1,hu.2]
  have hs := balancedShift_stepBounds hU
  have hrow : TiltedPositive.Row r.exponent p (balancedShift u) ((r.rho:ℝ)/unit) r.stepWeight r.env.profile :=
    ok.balanced_adjoint_le hp hU (by decide : 0 < (1:ℕ)) hord
  have hm := TiltedPositive.moment_le r.exponent b (fun d => (hp d).1)
    (fun d => abs_le.mpr (hs.range d)) hV hg
    (show 0 < (spacing:ℝ) by norm_num)
    (fun x hx => by simpa only [Nat.cast_one, mul_one] using r.env.profile_lower hord hx)
    hG₀ (fun x _ => hG x) (show 0 < (1:ℝ) by norm_num)
    (fun x _ => ok.stepWeight_ge_one x) (show 0 ≤ (r.rho:ℝ)/unit by positivity) hrow
  have hop : TiltedPositive.op p (balancedShift u) = BalancedSchedule.tiltTransfer u h := by
    exact TiltedPositive.op_eq_balanced h u
  rw [hop] at hm
  exact ⟨hm.1, hm.2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))⟩

end Favard.BalancedPositiveCert
