import Favard.RelativeBins
import Favard.RelativeSpatial
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! Negative moment transfer on a bin for the actual moving-prefix kernel. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard

private theorem profile_nonneg (m : ℕ) (z x : ℝ) : 0 ≤ relativeProfile m z x := by
  rw [relativeProfile_eq_sum]
  exact mul_nonneg (kernelScale_pos m).le (sum_nonneg fun v _ => sum_nonneg fun w _ => le_max_right _ _)

private theorem profile_continuous (m : ℕ) : Continuous fun u : ℝ × ℝ => relativeProfile m u.1 u.2 := by
  simp_rw [relativeProfile_eq_sum]
  unfold relativeTerminal tent
  fun_prop

/-- Jensen for the negative integer power, using fixed uniform weights on a nonempty finset. -/
theorem inverseBins_jensen {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ)
    (hf : ∀ w ∈ S, 0 < f w) (p : ℕ) :
    ((S.card : ℝ) / (∑ w ∈ S, f w))^p ≤ (S.card : ℝ)⁻¹ * ∑ w ∈ S, (f w)⁻¹^p := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hw : ∑ _w ∈ S, (S.card : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul,hn.ne']
  have h := (convexOn_zpow (𝕜 := ℝ) (-(p : ℤ))).map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹)
    (p := f) (fun _ _ => inv_nonneg.mpr hn.le) hw hf
  simpa only [smul_eq_mul, ← mul_sum, zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev,
    inv_inv, div_eq_mul_inv, mul_comm (∑ w ∈ S, f w)⁻¹] using h

/-- Center prefixes kept throughout an angular bin. -/
def inverseBinsStable (m : ℕ) (z r : ℝ) : Finset (DifferenceWord m × DifferenceWord m) := by
  classical
  exact univ.filter (fun w => |relativeArgument w z| ≤ 1-2*r)

private theorem inverseBins_mem {m : ℕ} {w : DifferenceWord m × DifferenceWord m} {z r : ℝ} :
    w ∈ inverseBinsStable m z r ↔ |relativeArgument w z| ≤ 1-2*r := by classical simp [inverseBinsStable]

private theorem inverseBins_mass (m : ℕ) {z ε r : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hx : |3-6*z| ≤ 1-ε) (hr : 0 ≤ r) (hr' : 2*r*(384+1/ε) ≤ 1/2) :
    2 * triangleKernel m z ≤ kernelScale m * (inverseBinsStable m z r).card := by
  classical
  have h := relativeBinInteriorMass_ge m hz hε hx hr hr'
  rw [relativePrefixMass_eq_card] at h
  convert h using 3
  apply congrArg Finset.card
  apply Finset.ext
  intro w
  rw [inverseBins_mem, mem_filter]
  simp only [Finset.mem_univ,true_and,relativeTerminal_moving_eq_div,relativeArgument]

private theorem inverseBins_stays {m : ℕ} {z z' r : ℝ} {w : DifferenceWord m × DifferenceWord m}
    (hw : w ∈ inverseBinsStable m z r) (h : |z'-z| ≤ r*kernelScale m/8) :
    |relativeArgument w z'| ≤ 1-r := by
  have hw' := inverseBins_mem.mp hw
  simpa only [relativeTerminal_moving_eq_div, relativeArgument] using
    (relativeBinInterior_stays w.1 w.2 (by simpa only [relativeTerminal_moving_eq_div,relativeArgument] using hw') h)

private theorem inverseBins_split_le (m b : ℕ) (z : ℝ) (S : Finset (DifferenceWord m × DifferenceWord m)) :
    kernelScale m * (∑ w ∈ S, relativeProfile b z (relativeArgument w z)) ≤ 4*triangleKernel (m+b) z := by
  rw [triangleKernel_eq_relativeProfile, relativeProfile_add]
  simp only [show ∀ (a : ℝ), 4*(a/4) = a by intro a; ring, relativeTerminal_moving_eq_div]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun w => relativeProfile b z (relativeArgument w z))
    (subset_univ S) (fun _ _ _ => profile_nonneg _ _ _)
  rw [Fintype.sum_prod_type] at h
  exact mul_le_mul_of_nonneg_left h (kernelScale_pos m).le

private theorem inverseBins_freeze (b : ℕ) {c z r : ℝ} (hc : c ∈ Icc (1/3:ℝ) (1/2))
    (hz : z ∈ Icc (1/3:ℝ) (1/2)) (hr : 0 < r) {x : ℝ} (hx : |x| ≤ 1-r)
    (hd : |z-c| ≤ kernelScale b/8) :
    relativeProfile b c x ≤ Real.exp (384+1/r)*relativeProfile b z x := by
  have h := (abs_le.mp (abs_log_relativeProfile_fixed_le b hz hc hr hx (by rwa [abs_sub_comm]))).2
  have h₁ : 2*|c-z|/kernelScale b ≤ 1 := by
    rw [div_le_iff₀ (kernelScale_pos b), one_mul, abs_sub_comm]
    linarith [kernelScale_pos b]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 384+1/r by positivity)
  have h₃ := Real.exp_le_exp.mpr (show Real.log (relativeProfile b c x) ≤
      (384+1/r)+Real.log (relativeProfile b z x) by linarith)
  rwa [Real.exp_log (relativeProfile_pos b hc hr hx), Real.exp_add,
    Real.exp_log (relativeProfile_pos b hz hr hx)] at h₃

/-- The inverse moment at each angular point is bounded by a fixed average of
spatial inverse powers. The initial rate is compared at the bin center. -/
theorem inverseBins_point (m b p : ℕ) (hb : b ≤ m) {c z ε r : ℝ}
    (hc : c ∈ Icc (1/3:ℝ) (1/2)) (hz : z ∈ Icc (1/3:ℝ) (1/2))
    (hε : 0 < ε) (hcε : |3-6*c| ≤ 1-ε) (hzε : |3-6*z| ≤ 1-ε)
    (hr : 0 < r) (hr' : 2*r*(384+1/ε) ≤ 1/2)
    (hd : |z-c| ≤ kernelScale m/32) (hd' : |z-c| ≤ r*kernelScale m/8) :
    (triangleKernel m z / triangleKernel (m+b) z)^p ≤
      (2*Real.exp (384+1/ε)*Real.exp (384+1/r))^p *
        ((inverseBinsStable m c r).card : ℝ)⁻¹ *
          ∑ w ∈ inverseBinsStable m c r, (relativeProfile b c (relativeArgument w z))⁻¹^p := by
  classical
  let S := inverseBinsStable m c r
  let K := Real.exp (384+1/ε)
  let H := Real.exp (384+1/r)
  let f (w : DifferenceWord m × DifferenceWord m) := relativeProfile b c (relativeArgument w z)
  have hK : 0 < K := Real.exp_pos _
  have hH : 0 < H := Real.exp_pos _
  have hδ := kernelScale_pos m
  have hD := triangleKernel_pos_of_interior m hc hε hcε
  have hF := triangleKernel_pos_of_interior (m+b) hz hε hzε
  have hmass := inverseBins_mass m hc hε hcε hr.le hr'
  change 2*triangleKernel m c ≤ kernelScale m*(S.card : ℝ) at hmass
  have hs : S.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh] at hmass
    simp only [Finset.card_empty,Nat.cast_zero,mul_zero] at hmass
    linarith
  have hs' : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hst (w) (hw : w ∈ S) := inverseBins_stays hw hd'
  have hf (w) (hw : w ∈ S) : 0 < f w := relativeProfile_pos b hc hr (hst w hw)
  have hsum : 0 < ∑ w ∈ S, f w := sum_pos hf hs
  have hscale : kernelScale m ≤ kernelScale b := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
  have hbin : |z-c| ≤ kernelScale b/8 := by linarith
  have hsub := sum_le_sum (s := S) fun w hw => inverseBins_freeze b hc hz hr (hst w hw) hbin
  have hsub' : ∑ w ∈ S, f w ≤ H * ∑ w ∈ S, relativeProfile b z (relativeArgument w z) := by
    simpa only [← mul_sum] using hsub
  have hsplit := inverseBins_split_le m b z S
  have hcost : kernelScale m * (∑ w ∈ S, f w) ≤ H*(4*triangleKernel (m+b) z) := calc
    _ ≤ kernelScale m*(H*∑ w ∈ S, relativeProfile b z (relativeArgument w z)) :=
      mul_le_mul_of_nonneg_left hsub' hδ.le
    _ = H*(kernelScale m*∑ w ∈ S, relativeProfile b z (relativeArgument w z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsplit hH.le
  have hcomp := triangleKernel_le_of_bin m m le_rfl hc hz hε hcε hzε hd
  have h₁ : 8*|z-c|/kernelScale m ≤ 1 := (div_le_iff₀ hδ).mpr (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 384+1/ε by positivity)
  have hcomp' : triangleKernel m z ≤ K*triangleKernel m c :=
    hcomp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by simpa using h₂)) hD.le)
  have hm : triangleKernel m z ≤ K*(kernelScale m*(S.card : ℝ))/2 := by
    linarith only [hcomp', mul_le_mul_of_nonneg_left hmass hK.le]
  have hqs : triangleKernel m z / triangleKernel (m+b) z ≤
      (2*K*H)*((S.card : ℝ)/(∑ w ∈ S, f w)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hF hsum]
    calc
      _ ≤ (K*(kernelScale m*(S.card : ℝ))/2)*(∑ w ∈ S, f w) :=
        mul_le_mul_of_nonneg_right hm hsum.le
      _ = (K*(S.card : ℝ)/2)*(kernelScale m*(∑ w ∈ S, f w)) := by ring
      _ ≤ (K*(S.card : ℝ)/2)*(H*(4*triangleKernel (m+b) z)) :=
        mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = _ := by ring
  have hpow := pow_le_pow_left₀ (div_nonneg (triangleKernel_pos_of_interior m hz hε hzε).le hF.le) hqs p
  rw [mul_pow] at hpow
  exact (hpow.trans (mul_le_mul_of_nonneg_left (inverseBins_jensen S hs f hf p) (by positivity))).trans_eq
    (by simp only [mul_assoc]; rfl)

end Favard
