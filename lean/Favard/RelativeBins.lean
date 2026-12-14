import Favard.RelativeBinsCore
import Mathlib.Data.Finset.Lattice.Fold

/-! Binwise comparisons of prefix mass, spatial profiles, and the angular rates. -/

noncomputable section
open Finset Set
namespace Favard

/-- The weighted count of a fixed set of ordered difference prefixes. -/
def relativePrefixMass (m : ℕ) (P : DifferenceWord m → DifferenceWord m → Prop) : ℝ := by
  classical
  exact kernelScale m * ∑ v : DifferenceWord m, ∑ w : DifferenceWord m, if P v w then 1 else 0

theorem relativePrefixMass_eq_card (m : ℕ) (P : DifferenceWord m → DifferenceWord m → Prop)
    [DecidablePred (fun vw : DifferenceWord m × DifferenceWord m => P vw.1 vw.2)] :
    relativePrefixMass m P = kernelScale m *
      ((univ.filter (fun vw : DifferenceWord m × DifferenceWord m => P vw.1 vw.2)).card : ℝ) := by
  classical
  unfold relativePrefixMass
  congr 1
  rw [natCast_card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases hp : P v w <;> simp [hp]

private def relativeWideMass (m : ℕ) (z x : ℝ) : ℝ :=
  kernelScale m * ∑ v : DifferenceWord m, ∑ w : DifferenceWord m, widenedActive (relativeTerminal z x v w)

private theorem relativeWideMass_le (m : ℕ) {z x ε : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |x| ≤ 1-ε) :
    relativeWideMass m z x ≤ (384+1/ε)*relativeProfile m z x := by
  unfold relativeWideMass relativeProfile relativeTerminal
  rw [← transfer_iterate_eq_prefix_sum m z x widenedActive, ← mul_assoc, mul_comm (384+1/ε), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (transfer_iterate_widened_le_tent (by linarith [hz.1]) (by linarith [hz.2]) m hε hx)
    (kernelScale_pos m).le

theorem relativeProfile_pos (m : ℕ) {z x ε : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |x| ≤ 1-ε) : 0 < relativeProfile m z x := by
  unfold relativeProfile
  have htent : ε ≤ tent x := (show ε ≤ 1-|x| by linarith).trans (le_max_left _ _)
  exact mul_pos (kernelScale_pos m) (hε.trans_le (htent.trans
    (transfer_iterate_tent_ge_tent (by linarith [hz.1]) (by linarith [hz.2]) m x)))

/-- The moving-start terminal state in the coordinates of the angle density. -/
theorem relativeTerminal_moving (m : ℕ) (z : ℝ) (v w : DifferenceWord m) :
    relativeTerminal z (3-6*z) v w =
      (4:ℝ)^m * (kernelA v - (kernelA v + kernelB w)*z) := by
  unfold relativeTerminal kernelScale kernelA kernelB
  rw [one_div, inv_pow, div_eq_mul_inv, inv_inv]
  ring

theorem relativeTerminal_moving_eq_div (m : ℕ) (z : ℝ) (v w : DifferenceWord m) :
    relativeTerminal z (3-6*z) v w =
      (kernelA v - (kernelA v + kernelB w)*z) / kernelScale m := by
  unfold relativeTerminal kernelA kernelB
  congr 1
  ring

theorem triangleKernel_eq_relativeProfile (m : ℕ) (z : ℝ) :
    triangleKernel m z = relativeProfile m z (3-6*z)/4 := by
  rw [triangleKernel_eq_transfer]
  unfold relativeProfile kernelScale
  rw [pow_succ]
  ring

/-- Terminal-state motion at fixed depth is controlled by the initial-state and slope motion. -/
theorem abs_relativeTerminal_sub_le {m : ℕ} (z z' x x' : ℝ) (v w : DifferenceWord m) :
    |relativeTerminal z' x' v w - relativeTerminal z x v w| ≤
      (|x'-x| + 2*|z'-z|)/kernelScale m := by
  have hp (u : DifferenceWord m) : |differencePrefix u| ≤ 1 := by
    have h := differencePrefix_bounds u
    exact abs_le.mpr ⟨by linarith [h.1, kernelScale_pos m], by linarith [h.2, kernelScale_pos m]⟩
  have hdiff : |differencePrefix w - differencePrefix v| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hp w, hp v])
  unfold relativeTerminal
  rw [← sub_div, show x' + (1-z')*differencePrefix v + z'*differencePrefix w -
      (x+(1-z)*differencePrefix v+z*differencePrefix w) =
      (x'-x)+(z'-z)*(differencePrefix w-differencePrefix v) by ring,
    abs_div, abs_of_pos (kernelScale_pos m)]
  apply div_le_div_of_nonneg_right _ (kernelScale_pos m).le
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)

private theorem abs_movingStart_sub (z z' : ℝ) : |(3-6*z')-(3-6*z)| = 6*|z'-z| := by
  rw [show (3-6*z')-(3-6*z) = -6*(z'-z) by ring, abs_mul]
  norm_num

theorem abs_relativeTerminal_moving_sub_le {m : ℕ} (z z' : ℝ) (v w : DifferenceWord m) :
    |relativeTerminal z' (3-6*z') v w - relativeTerminal z (3-6*z) v w| ≤
      8*|z'-z|/kernelScale m := by
  have h := abs_relativeTerminal_sub_le z z' (3-6*z) (3-6*z') v w
  rw [abs_movingStart_sub, show 6*|z'-z|+2*|z'-z| = 8*|z'-z| by ring] at h
  exact h

private theorem prefixMass_le_wide (m : ℕ) (z x : ℝ)
    (P : DifferenceWord m → DifferenceWord m → Prop)
    (hP : ∀ v w, P v w → |relativeTerminal z x v w| < 5/4) :
    relativePrefixMass m P ≤ relativeWideMass m z x := by
  classical
  unfold relativePrefixMass relativeWideMass
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun w _ => ?_)
    (kernelScale_pos m).le
  by_cases h : P v w
  · simp only [h, ite_true, widenedActive, hP v w h, le_rfl]
  · simp only [h, ite_false, widenedActive]
    split <;> norm_num

/-- The mass of all prefixes active anywhere within a small angular bin is
bounded by the angular rate at the bin center. -/
theorem relativeBinActiveMass_le (m : ℕ) {z ε : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |3-6*z| ≤ 1-ε) :
    relativePrefixMass m (fun v w => ∃ z', |z'-z| ≤ kernelScale m/32 ∧
      |relativeTerminal z' (3-6*z') v w| < 1) ≤ (4*(384+1/ε))*triangleKernel m z := by
  have hwide (v w : DifferenceWord m) :
      (∃ z', |z'-z| ≤ kernelScale m/32 ∧ |relativeTerminal z' (3-6*z') v w| < 1) →
        |relativeTerminal z (3-6*z) v w| < 5/4 := by
    rintro ⟨z', hdist, hactive⟩
    have hm := (abs_relativeTerminal_moving_sub_le z z' v w).trans
      (show 8*|z'-z|/kernelScale m ≤ 1/4 from
        (div_le_iff₀ (kernelScale_pos m)).mpr (by linarith))
    have htri : |relativeTerminal z (3-6*z) v w| ≤
        |relativeTerminal z' (3-6*z') v w| +
        |relativeTerminal z' (3-6*z') v w - relativeTerminal z (3-6*z) v w| := by
      convert abs_sub (relativeTerminal z' (3-6*z') v w)
        (relativeTerminal z' (3-6*z') v w - relativeTerminal z (3-6*z) v w) using 2
      ring
    linarith only [htri, hactive, hm]
  rw [triangleKernel_eq_relativeProfile]
  exact ((prefixMass_le_wide m z (3-6*z) _ hwide).trans
    (relativeWideMass_le m hz hε hx)).trans_eq (by ring)

/-- The center prefixes that retain a fixed margin from the boundary carry at
least half of the center tent mass. -/
theorem relativeBinInteriorMass_ge (m : ℕ) {z ε r : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |3-6*z| ≤ 1-ε) (hr : 0 ≤ r)
    (hr' : 2*r*(384+1/ε) ≤ 1/2) :
    2 * triangleKernel m z ≤ relativePrefixMass m
      (fun v w => |relativeTerminal z (3-6*z) v w| ≤ 1-2*r) := by
  classical
  let x := 3-6*z
  let P (v w : DifferenceWord m) := |relativeTerminal z x v w| ≤ 1-2*r
  have hpoint (v w : DifferenceWord m) : tent (relativeTerminal z x v w) ≤
      (if P v w then 1 else 0) + 2*r*widenedActive (relativeTerminal z x v w) := by
    let y := relativeTerminal z x v w
    change tent y ≤ (if |y| ≤ 1-2*r then 1 else 0) + 2*r*widenedActive y
    by_cases h : |y| ≤ 1-2*r
    · rw [ite_eq_left h]
      have ht : tent y ≤ 1 := max_le (by linarith [abs_nonneg y]) (by norm_num)
      have hn : 0 ≤ widenedActive y := by unfold widenedActive; split <;> norm_num
      exact ht.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hn))
    · rw [ite_eq_right h, zero_add]
      by_cases hwide : |y| < 5/4
      · rw [widenedActive, ite_eq_left hwide, mul_one]
        exact max_le (by linarith [lt_of_not_ge h]) (by positivity)
      · rw [widenedActive, ite_eq_right hwide, mul_zero]
        exact max_le (by linarith [le_of_not_gt hwide]) le_rfl
  have hprofile : relativeProfile m z x ≤ relativePrefixMass m P + (2*r)*relativeWideMass m z x := by
    rw [relativeProfile_eq_sum, relativePrefixMass, relativeWideMass]
    calc
      _ ≤ kernelScale m * (∑ v : DifferenceWord m, ∑ w : DifferenceWord m,
          ((if P v w then 1 else 0) + 2*r*widenedActive (relativeTerminal z x v w))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun w _ => hpoint v w)
          (kernelScale_pos m).le
      _ = _ := by simp only [sum_add_distrib, ← mul_sum]; ring
  have htail : (2*r)*relativeWideMass m z x ≤ (1/2)*relativeProfile m z x := by
    exact (mul_le_mul_of_nonneg_left (relativeWideMass_le m hz hε hx) (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr' (relativeProfile_pos m hz hε hx).le)
  rw [triangleKernel_eq_relativeProfile]
  change 2*(relativeProfile m z x/4) ≤ relativePrefixMass m P
  linarith only [hprofile, htail]

/-- A center prefix with margin `2r` retains margin `r` throughout a smaller bin. -/
theorem relativeBinInterior_stays {m : ℕ} {z z' r : ℝ} (v w : DifferenceWord m)
    (hcenter : |relativeTerminal z (3-6*z) v w| ≤ 1-2*r)
    (hbin : |z'-z| ≤ r*kernelScale m/8) : |relativeTerminal z' (3-6*z') v w| ≤ 1-r := by
  have hmove := abs_relativeTerminal_moving_sub_le z z' v w
  have hs : 8*|z'-z|/kernelScale m ≤ r :=
    (div_le_iff₀ (kernelScale_pos m)).mpr (by linarith only [hbin])
  have htri : |relativeTerminal z' (3-6*z') v w| ≤
      |relativeTerminal z (3-6*z) v w| +
      |relativeTerminal z' (3-6*z') v w-relativeTerminal z (3-6*z) v w| := by
    convert abs_add_le (relativeTerminal z (3-6*z) v w)
      (relativeTerminal z' (3-6*z') v w-relativeTerminal z (3-6*z) v w) using 2
    ring
  linarith only [hcenter, hmove, hs, htri]

private theorem abs_tent_sub_le_widened {x x' d : ℝ} (hd : |x'-x| ≤ d) (hd₀ : d ≤ 1/4) :
    |tent x'-tent x| ≤ d*widenedActive x := by
  by_cases h : |x| < 5/4
  · rw [widenedActive, ite_eq_left h, mul_one]
    exact (tent_lipschitz _ _).trans hd
  · have hx : 5/4 ≤ |x| := le_of_not_gt h
    have htri : |x| ≤ |x'| + |x'-x| := by
      convert abs_sub x' (x'-x) using 2
      ring
    have hx' : 1 ≤ |x'| := by linarith only [hx,htri,hd,hd₀]
    rw [widenedActive, ite_eq_right h, mul_zero, tent, tent,
      max_eq_right (show 1-|x| ≤ 0 by linarith), max_eq_right (sub_nonpos.mpr hx'),
      sub_zero, abs_zero]

/-- A relative finite-difference bound for trajectories with variable initial states. -/
theorem abs_relativeProfile_sub_le (m : ℕ) {z z' x x' ε : ℝ}
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hε : 0 < ε) (hx : |x| ≤ 1-ε)
    (hd : (|x'-x| + 2*|z'-z|)/kernelScale m ≤ 1/4) :
    |relativeProfile m z' x' - relativeProfile m z x| ≤
      ((384+1/ε)*((|x'-x| + 2*|z'-z|)/kernelScale m)) * relativeProfile m z x := by
  let d := (|x'-x| + 2*|z'-z|)/kernelScale m
  let f (v w : DifferenceWord m) := tent (relativeTerminal z' x' v w) - tent (relativeTerminal z x v w)
  have hdpos : 0 ≤ d := by dsimp [d]; positivity [kernelScale_pos m]
  have hterm (v w : DifferenceWord m) : |f v w| ≤ d*widenedActive (relativeTerminal z x v w) :=
    abs_tent_sub_le_widened (abs_relativeTerminal_sub_le z z' x x' v w) hd
  conv_lhs => rw [relativeProfile_eq_sum, relativeProfile_eq_sum, ← mul_sub, abs_mul,
    abs_of_pos (kernelScale_pos m)]
  simp only [← sum_sub_distrib]
  change kernelScale m * |∑ v : DifferenceWord m, ∑ w : DifferenceWord m, f v w| ≤ _
  have habs : |∑ v : DifferenceWord m, ∑ w : DifferenceWord m, f v w| ≤
      ∑ v : DifferenceWord m, ∑ w : DifferenceWord m, |f v w| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  calc
    _ ≤ kernelScale m * (∑ v : DifferenceWord m, ∑ w : DifferenceWord m, |f v w|) :=
      mul_le_mul_of_nonneg_left habs (kernelScale_pos m).le
    _ ≤ kernelScale m * (∑ v : DifferenceWord m, ∑ w : DifferenceWord m,
        d*widenedActive (relativeTerminal z x v w)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun w _ => hterm v w)
        (kernelScale_pos m).le
    _ = d * relativeWideMass m z x := by unfold relativeWideMass; simp only [← mul_sum]; ring
    _ ≤ d * ((384+1/ε)*relativeProfile m z x) :=
      mul_le_mul_of_nonneg_left (relativeWideMass_le m hz hε hx) hdpos
    _ = _ := by dsimp [d]; ring

private theorem abs_log_sub_le_of_relative {u v E : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : |v-u| ≤ E*u) (h₂ : |u-v| ≤ E*v) : |Real.log v-Real.log u| ≤ E := by
  have hbound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |a-b| ≤ E*b) :
      Real.log a-Real.log b ≤ E := by
    rw [← Real.log_div ha.ne' hb.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
    rw [show a/b-1 = (a-b)/b by rw [sub_div, div_self hb.ne']]
    exact (div_le_iff₀ hb).mpr ((le_abs_self _).trans h)
  exact abs_le.mpr ⟨by linarith only [hbound hu hv h₂], hbound hv hu h₁⟩

/-- Logarithmic bin control for a profile, with both starts in the same interior margin. -/
theorem abs_log_relativeProfile_sub_le (m : ℕ) {z z' x x' ε : ℝ}
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hz' : z' ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |x| ≤ 1-ε) (hx' : |x'| ≤ 1-ε)
    (hd : (|x'-x| + 2*|z'-z|)/kernelScale m ≤ 1/4) :
    |Real.log (relativeProfile m z' x') - Real.log (relativeProfile m z x)| ≤
      (384+1/ε)*((|x'-x| + 2*|z'-z|)/kernelScale m) := by
  refine abs_log_sub_le_of_relative (relativeProfile_pos m hz hε hx)
    (relativeProfile_pos m hz' hε hx') (abs_relativeProfile_sub_le m hz hε hx hd) ?_
  have hd' : (|x-x'| + 2*|z-z'|)/kernelScale m ≤ 1/4 := by
    simpa only [abs_sub_comm x x', abs_sub_comm z z'] using hd
  simpa only [abs_sub_comm x x', abs_sub_comm z z'] using
    abs_relativeProfile_sub_le m hz' hε hx' hd'

/-- At a fixed interior state only the slope contributes to the log variation. -/
theorem abs_log_relativeProfile_fixed_le (m : ℕ) {z z' x ε : ℝ}
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hz' : z' ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |x| ≤ 1-ε) (hbin : |z'-z| ≤ kernelScale m/8) :
    |Real.log (relativeProfile m z' x) - Real.log (relativeProfile m z x)| ≤
      (384+1/ε)*(2*|z'-z|/kernelScale m) := by
  have hd : (|x-x| + 2*|z'-z|)/kernelScale m ≤ 1/4 := by
    simp only [sub_self, abs_zero, zero_add]
    exact (div_le_iff₀ (kernelScale_pos m)).mpr (by linarith)
  simpa only [sub_self, abs_zero, zero_add] using
    abs_log_relativeProfile_sub_le m hz hz' hε hx hx hd

/-- The moving-start rate has log variation at most a constant times the
bin width divided by the transfer scale. -/
theorem abs_log_triangleKernel_sub_le (m : ℕ) {z z' ε : ℝ}
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hz' : z' ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |3-6*z| ≤ 1-ε) (hx' : |3-6*z'| ≤ 1-ε)
    (hbin : |z'-z| ≤ kernelScale m/32) :
    |Real.log (triangleKernel m z') - Real.log (triangleKernel m z)| ≤
      (384+1/ε)*(8*|z'-z|/kernelScale m) := by
  have he : |(3-6*z')-(3-6*z)| + 2*|z'-z| = 8*|z'-z| := by rw [abs_movingStart_sub]; ring
  have hd : (|(3-6*z')-(3-6*z)| + 2*|z'-z|)/kernelScale m ≤ 1/4 := by
    rw [he]
    exact (div_le_iff₀ (kernelScale_pos m)).mpr (by linarith)
  rw [triangleKernel_eq_relativeProfile, triangleKernel_eq_relativeProfile,
    Real.log_div (relativeProfile_pos m hz' hε hx').ne' (by norm_num),
    Real.log_div (relativeProfile_pos m hz hε hx).ne' (by norm_num), sub_sub_sub_cancel_right]
  simpa only [he] using abs_log_relativeProfile_sub_le m hz hz' hε hx hx' hd

/-- A closed angle interval bounded away from the tiling angle has a uniform interior margin. -/
theorem abs_movingStart_le_of_mem_Icc {α z : ℝ} (hz : z ∈ Icc α (1/2:ℝ)) :
    |3-6*z| ≤ 1-(6*α-2) := by
  rw [abs_of_nonneg (by linarith [hz.2] : 0 ≤ 3-6*z)]
  linarith [hz.1]

theorem triangleKernel_pos_of_interior (m : ℕ) {z ε : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |3-6*z| ≤ 1-ε) : 0 < triangleKernel m z := by
  rw [triangleKernel_eq_relativeProfile]
  exact div_pos (relativeProfile_pos m hz hε hx) (by norm_num)

/-- Every rate through the bin depth is comparable at two points of that bin. -/
theorem triangleKernel_le_of_bin (m j : ℕ) (hj : j ≤ m) {z z' ε : ℝ}
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hz' : z' ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |3-6*z| ≤ 1-ε) (hx' : |3-6*z'| ≤ 1-ε)
    (hbin : |z'-z| ≤ kernelScale m/32) :
    triangleKernel j z' ≤ Real.exp ((384+1/ε)*(8*|z'-z|/kernelScale m))*triangleKernel j z := by
  have hs : kernelScale m ≤ kernelScale j :=
    pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hj
  have hbin' : |z'-z| ≤ kernelScale j/32 := by linarith only [hs,hbin]
  have hlog := (abs_le.mp (abs_log_triangleKernel_sub_le j hz hz' hε hx hx' hbin')).2
  have hrate : Real.log (triangleKernel j z') - Real.log (triangleKernel j z) ≤
      (384+1/ε)*(8*|z'-z|/kernelScale m) :=
    hlog.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (kernelScale_pos m) hs) (by positivity))
  have h := Real.exp_le_exp.mpr (by linarith only [hrate] :
    Real.log (triangleKernel j z') ≤ (384+1/ε)*(8*|z'-z|/kernelScale m) + Real.log (triangleKernel j z))
  rwa [Real.exp_add, Real.exp_log (triangleKernel_pos_of_interior j hz' hε hx'),
    Real.exp_log (triangleKernel_pos_of_interior j hz hε hx)] at h

/-- The maximum of one and all the rates through a given depth. -/
def trianglePrefixMax (m : ℕ) (z : ℝ) : ℝ :=
  max 1 ((range (m+1)).sup' (by exact ⟨0, mem_range.mpr (Nat.zero_lt_succ m)⟩) (fun j => triangleKernel j z))

/-- The normalized prefix maximum `T_m` in angular coordinates. -/
def trianglePrefixRatio (m : ℕ) (z : ℝ) : ℝ := trianglePrefixMax m z / triangleKernel m z

private theorem trianglePrefixMax_le (m : ℕ) {z z' C : ℝ} (hC : 1 ≤ C)
    (h : ∀ j ≤ m, triangleKernel j z' ≤ C * triangleKernel j z) :
    trianglePrefixMax m z' ≤ C * trianglePrefixMax m z := by
  have htop : 1 ≤ trianglePrefixMax m z := le_max_left _ _
  unfold trianglePrefixMax at ⊢
  refine max_le (htop.trans (le_mul_of_one_le_left (zero_le_one.trans htop) hC)) ?_
  refine sup'_le _ _ fun j hj => (h j (Nat.lt_succ_iff.mp (mem_range.mp hj))).trans ?_
  exact mul_le_mul_of_nonneg_left ((le_sup' (fun i => triangleKernel i z) hj).trans (le_max_right _ _))
    (zero_le_one.trans hC)

/-- Bin comparability of the prefix maximum divided by the rate at the last depth. -/
theorem trianglePrefixRatio_le_of_bin (m : ℕ) {z z' ε : ℝ}
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hz' : z' ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |3-6*z| ≤ 1-ε) (hx' : |3-6*z'| ≤ 1-ε)
    (hbin : |z'-z| ≤ kernelScale m/32) :
    trianglePrefixRatio m z' ≤
      (Real.exp ((384+1/ε)*(8*|z'-z|/kernelScale m)))^2 * trianglePrefixRatio m z := by
  let C := Real.exp ((384+1/ε)*(8*|z'-z|/kernelScale m))
  have hC : 1 ≤ C := Real.one_le_exp (by positivity [kernelScale_pos m])
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have htop := trianglePrefixMax_le m hC
    (fun j hj => triangleKernel_le_of_bin m j hj hz hz' hε hx hx' hbin)
  have hden : triangleKernel m z ≤ C*triangleKernel m z' := by
    have h := triangleKernel_le_of_bin m m le_rfl hz' hz hε hx' hx
      (by simpa only [abs_sub_comm z z'] using hbin)
    simpa only [C, abs_sub_comm z z'] using h
  have hp := triangleKernel_pos_of_interior m hz hε hx
  have hp' := triangleKernel_pos_of_interior m hz' hε hx'
  have htop₀ : 0 ≤ trianglePrefixMax m z := le_max_of_le_left zero_le_one
  change trianglePrefixMax m z'/triangleKernel m z' ≤ C^2 * (trianglePrefixMax m z/triangleKernel m z)
  rw [← mul_div_assoc, div_le_div_iff₀ hp' hp]
  calc
    _ ≤ (C*trianglePrefixMax m z)*triangleKernel m z :=
      mul_le_mul_of_nonneg_right htop hp.le
    _ ≤ (C*trianglePrefixMax m z)*(C*triangleKernel m z') :=
      mul_le_mul_of_nonneg_left hden (mul_nonneg hC₀ htop₀)
    _ = _ := by ring

end Favard
