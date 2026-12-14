import Favard.ExteriorSummabilityMixed

/-! Integrating the reciprocal bootstrap against the two relative slope moment estimates. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

theorem integral_recipCost_relative_split {a b C H : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 0 ≤ C) (hI : exteriorInverseMomentInput a b C) (hX : exteriorDifferenceMomentInput a b H)
    {k m l : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) (hn : k+1=m+l) :
    let V := volume.real (Ioc a b)
    (∫ t in a..b, recipCost t k) ≤ (2*((k+1:ℕ):ℝ)+1)*exteriorMomentBase^l *
      (H/exteriorTau + C*((∫ t in Ioc a b, exteriorT m t) + (((k+1:ℕ):ℝ)+1)*V) +
        C*((∫ t in Ioc a b, exteriorT m t^2) + V)/exteriorRho^l) := by
  let μ := volume.restrict (Ioc a b)
  let n := k+1
  have hmn : m ≤ n := by dsimp [n]; omega
  have hnm : n-m = l := by dsimp [n]; omega
  let V := volume.real (Ioc a b)
  let B := reciprocalBlockB m n
  let F := reciprocalBlockC m n
  let x := reciprocalBlockX k m
  let R := exteriorRho^l
  let U := exteriorTau^l
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hT := exteriorT_continuousOn ha hb m
  have hQ (j : ℕ) := exteriorQ_continuousOn ha hb j n
  have hqI (j : ℕ) : Integrable (fun t => exteriorQ j n t^2) μ := (((hQ j).pow 2).intervalIntegrable_of_Icc hab).1
  have hold (v : ℕ) : Integrable (fun t => exteriorT m t^v*exteriorQ m n t^2) μ :=
    (((hT.pow _).mul ((hQ m).pow _)).intervalIntegrable_of_Icc hab).1
  have hsumI := integrable_finsetSum (Finset.Icc m n) (fun j _ => hqI j)
  have h1 : Integrable (fun t => exteriorT m t*exteriorQ m n t^2) μ := by simpa only [pow_one] using hold 1
  have hBI : Integrable B μ := h1.add hsumI
  have hFI : Integrable F μ := (hold 2).add (hqI m)
  have hxI : Integrable (fun t => x t^2) μ := by
    have hD (i : ℕ) := (continuousOn_energyIncrement i).mono (Icc_subset_Icc ha.le hb)
    have hcont : ContinuousOn x (Icc a b) := ((hD _).sub (hD _)).div (hD _)
      (fun t ht => (energyIncrement_pos m (ha.trans_le ht.1) (ht.2.trans hb)).ne')
    exact ((hcont.pow 2).intervalIntegrable_of_Icc hab).1
  have hXbound : (∫ t, x t^2 ∂μ)/U ≤ H/exteriorTau := by
    have h := hX m (l-1) (by omega)
    rw [show m+(l-1)+1=k+1 by omega,show m+(l-1)=k by omega] at h
    apply (div_le_iff₀ hU).mpr; apply h.trans_eq
    dsimp [U]; conv_rhs => rw [show l = (l-1)+1 by omega, pow_succ]; field_simp
  have hu (v : ℕ) (hv : v ≤ 2) : (∫ t, exteriorT m t^v * exteriorQ m n t^2 ∂μ) ≤
      C*R*∫ t, exteriorT m t^v ∂μ := by simpa only [← hn] using hI m l v hlm hv
  have hq (j : ℕ) (hj : j ∈ Finset.Icc m n) : (∫ t, exteriorQ j n t^2 ∂μ) ≤ C*R*V := by
    obtain ⟨hmj,hjn⟩ := Finset.mem_Icc.mp hj
    apply (exteriorQ_sq_integral hI hjn (by omega)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hC) measureReal_nonneg
  have hBbound : (∫ t, B t ∂μ)/R ≤ C*((∫ t, exteriorT m t ∂μ) + ((n:ℝ)+1)*V) := by
    change (∫ t, exteriorT m t*exteriorQ m n t^2 + ∑ j ∈ Finset.Icc m n, exteriorQ j n t^2 ∂μ)/R ≤ _
    rw [integral_add h1 hsumI,integral_finsetSum _ fun j _ => hqI j]
    apply (div_le_iff₀ hR).mpr
    have hu1 := hu 1 (by decide); simp only [pow_one] at hu1
    have hs := sum_le_sum hq; simp only [sum_const,nsmul_eq_mul] at hs
    have hc : ((Finset.Icc m n).card:ℝ) ≤ (n:ℝ)+1 := by rw [Nat.card_Icc]; exact_mod_cast (show n+1-m ≤ n+1 by omega)
    nlinarith only [hu1,hs,mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hC hR.le) measureReal_nonneg : 0≤C*R*V)]
  have hFbound : (∫ t, F t ∂μ)/R^2 ≤ C*((∫ t, exteriorT m t^2 ∂μ)+V)/R := by
    change (∫ t, exteriorT m t^2*exteriorQ m n t^2 + exteriorQ m n t^2 ∂μ)/R^2 ≤ _
    rw [integral_add (hold 2) (hqI m),sq,← div_div, div_le_div_iff_of_pos_right hR]
    apply (div_le_iff₀ hR).mpr
    nlinarith only [hu 2 (by decide), hq m (Finset.mem_Icc.mpr ⟨le_rfl,hmn⟩)]
  let A := (2*(n:ℝ)+1)*exteriorMomentBase^l
  have hA : 0 ≤ A := mul_nonneg (by positivity) (pow_nonneg exteriorMomentBase_mem.1.le _)
  have hL : Integrable (fun t => x t^2/U+B t/R) μ := (hxI.div_const _).add (hBI.div_const _)
  have hS : Integrable (fun t => x t^2/U+B t/R+F t/R^2) μ := hL.add (hFI.div_const _)
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ t, A*(x t^2/U+B t/R+F t/R^2) ∂μ := by
      apply integral_mono_ae (intervalIntegrable_recipCost k ha hab hb).1 (hS.const_mul A)
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with t ht
      exact recipCost_fourth_majorant hmn l (ha.trans ht.1) (ht.2.trans hb)
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hL (hFI.div_const _),integral_add (hxI.div_const _) (hBI.div_const _),
        integral_div,integral_div,integral_div]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hXbound hBbound) hFbound) hA

end Favard
