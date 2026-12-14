import Favard.LaggedRunPositiveCover
import Favard.LaggedScheduleCaps
import Favard.LaggedCoarsePositiveUpperVerified
import Favard.LaggedFlatSupport

/-! The actual certified moments and deterministic bounds selected by the J1 schedule. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard
open LaggedSchedule BalancedSchedule LaggedCoarsePositive

private theorem laggedFlatUpperCertificate {U : ℝ}
    (hu : U ∈ Icc (13821/18432:ℝ) (13827/18432)) :
    LaggedUpperCertificate U 0 (Real.exp (91/10000)) LaggedSpatial.flatUpper ((2:ℝ)^48) := by
  have hu' : U ∈ Icc (2879/3840:ℝ) (2881/3840) :=
    ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  exact ⟨Real.one_le_exp_iff.mpr (by norm_num),fun _ hx => LaggedSpatial.flatUpper_positive hx,
    fun _ hx => by simp [LaggedSpatial.flatUpper,not_le.mpr hx],LaggedSpatial.flatUpper_le,
    fun _ hx => by rw [laggedTiltedTransfer_flat]; exact LaggedSpatial.flatUpper_bound hu' hx⟩

theorem laggedScheduledUpper_cert (h : Fin 4) :
    ∃ (M : ℝ) (G : ℝ → ℝ), ∀ U ∈ Icc (13821/18432:ℝ) (13827/18432),
      LaggedUpperCertificate U (-(magnitude h.val:ℝ)) (Real.exp ((nu h.val:ℝ)/Q)) G M := by
  fin_cases h
  · obtain ⟨M, hM⟩ := upper144
    exact ⟨M,env144.profile,by norm_num [BalancedSchedule.magnitude,nu,Q] at hM ⊢; exact hM⟩
  · obtain ⟨M, hM⟩ := upper120
    exact ⟨M,env120.profile,by norm_num [BalancedSchedule.magnitude,nu,Q] at hM ⊢; exact hM⟩
  · obtain ⟨M, hM⟩ := upper72
    exact ⟨M,env72.profile,by norm_num [BalancedSchedule.magnitude,nu,Q] at hM ⊢; exact hM⟩
  · exact ⟨(2:ℝ)^48,LaggedSpatial.flatUpper,fun U hU => by
      have hc := laggedFlatUpperCertificate hU
      norm_num [BalancedSchedule.magnitude,nu,Q,LaggedSchedule.eta] at hc ⊢
      exact hc⟩

theorem laggedScheduled_deterministic_line :
    ∃ A ≥ (1:ℝ), ∀ (h : Fin 4) (P : List ℝ), (∀ i ∈ P, 0 ≤ i ∧ i ≤ 192) → ∀ (b : ℕ) (t : ℝ),
      t ∈ Icc laggedFirstGapLeft laggedFirstGapRight →
      laggedRunR P (-(magnitude h.val:ℝ)) b t ≤ A*Real.exp (((nu h.val:ℝ)/Q)*b) := by
  choose M G hM using laggedScheduledUpper_cert
  let A (h : Fin 4) := 73*laggedLowerCap+949*(M h)*laggedLowerCap^2
  have hMn (h : Fin 4) : 0 ≤ M h := (hM h (3/4) (by norm_num)).cap_nonneg
  have hA (h : Fin 4) : 0 ≤ A h := by
    dsimp [A]
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (hMn h)) (sq_nonneg _))
  refine ⟨1+∑ h, A h, le_add_of_nonneg_right (sum_nonneg fun h _ => hA h),?_⟩
  intro h P hP b t ht
  let z := laggedAngularCoordinate t
  let θ := ((nu h.val:ℝ)/Q)
  have hz : 3*z = laggedU t := by dsimp [z]; ring
  have hu : 3*z ∈ Icc (13821/18432:ℝ) (13827/18432) := by rw [hz]; exact laggedU_mem_walls ht
  let h' := -(magnitude h.val:ℝ)
  have hnon : h' ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
  have hbound := laggedActive_opposing_le (hM h _ hu) hu (B := {z}) (by simpa) hnon P hP b
    (by intro x hx; simp only [mem_singleton_iff] at hx; rw [hx,sub_self,abs_zero]; positivity)
  have htA := laggedTent_le_active {z} (P++List.replicate b h') (mem_singleton z)
  rw [hz] at hbound htA
  have hratio : laggedRunR P h' b t ≤ (A h)*(Real.exp θ)^b := by
    apply (div_le_iff₀ (laggedRunD_pos P ht)).mpr
    exact htA.trans hbound
  rw [← Real.exp_nat_mul,mul_comm (b:ℝ) θ] at hratio
  have hsum : A h ≤ 1+∑ j, A j :=
    (single_le_sum (f:=A) (fun j _ => hA j) (mem_univ h)).trans (le_add_of_nonneg_left zero_le_one)
  exact hratio.trans (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)

end Favard
