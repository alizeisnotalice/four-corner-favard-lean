import Favard.BalancedHistoryActiveMass

/-! Upper bounds used by the balanced active-mass and reblocked comparisons. -/
noncomputable section
open Set MeasureTheory Finset Classical
namespace Favard.TiltedPositiveAngular
open Favard.BalancedSchedule

/-- Passing a bounded upper test through a constant-law run, allowing the
spatial inequalities for the step test to hold only almost everywhere. -/
theorem run_tent_le_of_upper_test {U nu a B : ℝ} {h : ℤ} {g : ℝ → ℝ}
    (ha : 0 ≤ a)
    (ht : ∀ᵐ x ∂volume, tent x ≤ a*g x)
    (hg : ∀ᵐ x ∂volume, tiltTransfer U h g x ≤ Real.exp nu*g x)
    (hB : ∀ᵐ x ∂volume, g x ≤ B) (b : ℕ) (x : ℝ) :
    run U (List.replicate b h) tent x ≤ (a*B)*Real.exp (nu*b) := by
  have hy : ∀ᵐ y ∂volume,
      run U (List.replicate b h) tent y ≤ (a*Real.exp (nu*b))*g y := by
    induction b with
    | zero => simpa [run] using ht
    | succ b ih =>
      have hm := tiltTransfer_ae_mono U h ih
      simp only [List.replicate_succ,run,tiltTransfer_smul] at hm ⊢
      filter_upwards [hm,hg] with x hx hxg
      have he := mul_le_mul_of_nonneg_left hxg
        (mul_nonneg ha (Real.exp_pos (nu*b)).le)
      refine hx.trans (he.trans_eq ?_)
      rw [Nat.cast_succ, show nu*((b:ℝ)+1)=nu*b+nu by ring,Real.exp_add]
      ring
  let C := (a*B)*Real.exp (nu*b)
  have hAE : (fun y => max (run U (List.replicate b h) tent y) C) =ᵐ[volume.restrict univ]
      fun _ => C := by
    rw [Measure.restrict_univ]
    filter_upwards [hy,hB] with y hy hBy
    refine max_eq_right (hy.trans ?_)
    calc
      _ ≤ (a*Real.exp (nu*b))*B := mul_le_mul_of_nonneg_left hBy (by positivity)
      _ = C := by dsimp [C]; ring
  have hcont : Continuous tent := by unfold tent; fun_prop
  have he := Measure.eqOn_open_of_ae_eq (μ:=volume) hAE isOpen_univ
    ((continuous_run U _ hcont).max continuous_const).continuousOn continuousOn_const
  exact max_eq_right_iff.mp (he (mem_univ x))

private theorem run_tent_zero_outside {U x : ℝ} (hU : U ∈ strip) (Q : List ℤ)
    (hx : 1 ≤ |x|) : run U Q tent x = 0 := by
  rw [← wordSum_follow]
  refine (wordSum_congr_length Q (g:=fun _ => 0) ?_).trans ?_
  · intro d _
    have hd : 1 ≤ |follow U d x| := by
      apply le_of_not_gt
      exact fun h => not_lt_of_ge hx (follow_preserves_exterior hU d h)
    unfold tent
    exact max_eq_right (sub_nonpos.mpr hd)
  · simp [wordSum]

theorem four_historyDU_append_le_active {S : Set ℝ} {U C : ℝ} (P Q : List ℤ)
    (hS : S ⊆ strip) (hU : U ∈ S) (_hC : 0 ≤ C) (hRun : ∀ x, run U Q tent x ≤ C) :
    4*historyDU (P++Q) U ≤ C*activeMass S P := by
  unfold historyDU activeMass
  rw [← mul_assoc (4:ℝ), show (4:ℝ)*(1/4)=1 by norm_num,one_mul,run_append,← wordSum_follow,← wordSum_smul]
  apply wordSum_mono
  intro d _
  change run U Q tent (state d U) ≤ C*(if active S d then 1 else 0)
  by_cases hd : active S d
  · rw [ite_eq_left hd,mul_one]
    exact hRun _
  · rw [ite_eq_right hd,mul_zero]
    exact (run_tent_zero_outside (hS hU) Q
      (le_of_not_gt (fun hx => hd ⟨U,hU,hx⟩))).le

/-- The upper run comparison in (6), from the lower flat test and any
already-established whole-line exponential upper bound for the suffix law. -/
theorem historyRU_upper (P : List ℤ) (b : ℕ) (h : ℤ)
    {S : Set ℝ} {U eta tau sigma amin C nu : ℝ} {g : ℝ → ℝ}
    (hS : S ⊆ strip) (hU : U ∈ S)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^P.length))
    (hflat : FlatLowerTest U eta tau sigma g) (heta : Real.exp eta/2 < 1)
    (hamin : 0 < amin) (hP : ∀ h ∈ P, 0 ≤ h) (hmin : ∀ h ∈ P, amin ≤ extremeWeight h)
    (hD : 0 < historyDU P U) (hC : 0 ≤ C)
    (hRun : ∀ x, run U (List.replicate b h) tent x ≤ C*Real.exp (nu*b)) :
    historyRU P h b U ≤ (C*(1+8/amin)/((1-Real.exp eta/2)*tau*sigma))*Real.exp (nu*b) := by
  have hm := (activeMass_flat_comparison P 0 hS hU hdiam hflat heta hamin hP hmin).2
  simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,List.replicate_zero,List.append_nil] at hm
  have he := four_historyDU_append_le_active P (List.replicate b h) hS hU
    (mul_nonneg hC (Real.exp_pos _).le) hRun
  unfold historyRU
  apply (div_le_iff₀ hD).mpr
  have hh := he.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg hC (Real.exp_pos _).le))
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ)<4 by norm_num)).mp
  refine hh.trans_eq ?_
  ring

theorem interiorMass_le_historyDU (P : List ℤ) (U : ℝ) :
    interiorMass P U ≤ (64/3)*historyDU P U := by
  have he : (3/16)*interiorMass P U ≤ 4*historyDU P U := by
    unfold interiorMass historyDU
    rw [← mul_assoc (4:ℝ),show (4:ℝ)*(1/4)=1 by norm_num,one_mul,← wordSum_follow,← wordSum_smul]
    apply wordSum_mono
    intro d _
    by_cases hd : |state d U| ≤ 13/16
    · rw [ite_eq_left hd,mul_one]
      change (3/16:ℝ) ≤ tent (state d U)
      exact le_max_of_le_left (by linarith only [hd])
    · rw [ite_eq_right hd,mul_zero]
      exact le_max_right _ _
  linarith only [he]

end Favard.TiltedPositiveAngular
