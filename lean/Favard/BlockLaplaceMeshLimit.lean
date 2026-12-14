import Favard.BlockLaplaceMeshScalar
import Favard.BlockLaplaceRate

/-! Uniform delayed block estimates on the concrete logarithmic mesh. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Favard

set_option maxHeartbeats 550000 in
/-- Equations (4) and (5), the linear term, and the geometric mesh size give
the unconditional delayed-moment control on the polynomial windows. -/
theorem delayedBlockMomentControl_logarithmic :
    delayedBlockMomentControl (fun n _ => logarithmicLaplaceBlockMesh n) logarithmicLaplaceLag := by
  intro A hA γ hγ _
  obtain ⟨C,hC,hFinite⟩ := logarithmicLaplaceMesh_finite_moment_budget
  refine ⟨4*A^2*C,by positivity,?_⟩
  intro ε hε
  let Cv : ℝ := 1900000000
  obtain ⟨σ,hσ,hScalar⟩ := blockLaplaceExplicitScalarBudget_eventually_linear_defect
    hA hγ hC.le (show 0 ≤ Cv by norm_num [Cv]) hε
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPow := (tendsto_rpow_neg_atTop hγ).comp hNat
  have hGate := ((tendsto_rpow_atTop (show (0:ℝ) < 3 by norm_num)).comp hNat).eventually_ge_atTop ((1+A)/A)
  have hRate := hNat.eventually (blockVarianceRate_power_window hγ hσ)
  filter_upwards [blockLaplace_logarithmic_parameter_eventually,blockLaplace_polynomialShell_numeric hγ,
    hPow.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num), hGate,hRate,hScalar,
    logarithmicLaplaceBlockMesh_squareSize_tendsto.eventually_lt_const hε] with n hParams hShell haSmall
      hnA hRateN hScalarN hSize
  intro k a Q hlo hup
  change (1+A)/A ≤ (n:ℝ)^(3:ℝ) at hnA
  rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast] at hnA
  obtain ⟨hn,hθ,hdL,hLn⟩ := hParams
  obtain ⟨ha,_,hna⟩ := hShell a hlo hup
  have hn₁ : 0 < n := by omega
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn₁
  have hL : 0 < logarithmicBlockLength n := by
    have hd := delayDepth_large hn
    omega
  have ha' : a ≤ 1/8 := hup.trans haSmall.le
  have hDecay := blockLaplace_geometric_decay n hn₁
  obtain ⟨hB,hE⟩ := hFinite n A a (blockLaplaceDelayTheta n) (((n:ℝ)^2)⁻¹)
    (blockLaplaceDelayRho n) ((n:ℝ)^4) (((n:ℝ)^6)⁻¹) σ
    hn hdL hLn hnA hA ha ha' hna (zero_lt_one.trans_le hθ) (by positivity)
    (Real.rpow_pos_of_pos hn₀ _) (by positivity) hDecay.2 hDecay.1 hσ.le (hRateN a hlo hup)
  obtain ⟨g,hgi,hg,hgb⟩ := hB
  refine ⟨hSize.le,⟨g,hgi,hg,?_⟩,hE⟩
  exact hgb.trans ((logarithmicLaplaceMesh_budget_le_explicit n (C:=C) (R:=σ) (Cv:=Cv)
    hn₁ hA ha hL).trans (hScalarN a hlo hup))

theorem terminalShellLaplaceLaw_of_shellStepThirdMoment (hThird : shellStepThirdMoment) :
    terminalShellLaplaceLaw :=
  terminalShellLaplaceLaw_of_blockTaylorShellBudget
    (blockTaylorShellBudget_of_delayed_and_jump delayedBlockMomentControl_logarithmic
      (blockMeshJumpControl_logarithmic_of_shellStepThirdMoment hThird))

theorem shellLaplaceLaw_of_shellStepThirdMoment (hThird : shellStepThirdMoment) : shellLaplaceLaw :=
  shellLaplaceLaw_of_terminalShellLaplaceLaw (terminalShellLaplaceLaw_of_shellStepThirdMoment hThird)

end Favard
