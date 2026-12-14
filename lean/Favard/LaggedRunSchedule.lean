import Favard.LaggedRunAssembly
import Favard.LaggedScheduleSound

/-! The verified integer archive gives the strict costs for the actual
delayed sequence of digit laws. -/
noncomputable section
namespace Favard

def laggedArchivedCosts (p : Fin 6) : LaggedLowerCosts where
  decay := LaggedSchedule.d
  short := LaggedSchedule.short p
  long := LaggedSchedule.long p
  shortOpp i := LaggedSchedule.opponent p i false
  longOpp i := LaggedSchedule.opponent p i true
  shortAlpha i := LaggedSchedule.alpha p i false
  longAlpha i := LaggedSchedule.alpha p i true
  shortCap i := LaggedSchedule.cap p i false
  longCap i := LaggedSchedule.cap p i true

theorem laggedPsi_eq_schedule (h : ℝ) : laggedPsi h = LaggedSchedule.psi h := by
  rw [laggedPsi,laggedTiltZ_eq,LaggedSchedule.psi]
  congr 1
  unfold LaggedSchedule.weight
  ring

theorem laggedArchivedCosts_valid (p : Fin 6) : (laggedArchivedCosts p).Valid 192 := by
  refine ⟨by norm_num [LaggedLowerCosts.eta],
    fun _ hi => (LaggedSchedule.d_pos_and_le_decay hi).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change 0 ≤ ((LaggedSchedule.stageData p i).short:ℝ)/1000000000
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · exact (LaggedSchedule.stageBase p).1
  · exact (LaggedSchedule.stageBase p).2
  · intro i hi hi₀
    obtain ⟨ha, hmix, hcost⟩ := LaggedSchedule.stageStep p hi hi₀ false
    exact ⟨ha,hmix,laggedStageDiscrepancy_nonneg i _ _ ha hmix,by
      simpa only [Bool.false_eq_true,ite_false,LaggedSchedule.discrepancy,LaggedSchedule.shortTime,
        laggedStageDiscrepancy,laggedPsi_eq_schedule,laggedArchivedCosts,LaggedLowerCosts.b,
        BalancedSchedule.recurrenceCost] using hcost⟩
  · intro i hi hi₀
    obtain ⟨ha, hmix, hcost⟩ := LaggedSchedule.stageStep p hi hi₀ true
    exact ⟨ha,hmix,laggedStageDiscrepancy_nonneg i _ _ ha hmix,by
      simpa only [ite_true,LaggedSchedule.discrepancy,LaggedSchedule.longTime,LaggedSchedule.shortTime,
        laggedStageDiscrepancy,laggedPsi_eq_schedule,laggedArchivedCosts,LaggedLowerCosts.b,
        LaggedLowerCosts.B,laggedHistoryBeta,BalancedSchedule.recurrenceCost] using hcost⟩

private theorem laggedArchivedStage_end (p : Fin 6) :
    (LaggedSchedule.stageData p 192).long = laggedHistoryLong p := by
  fin_cases p <;> decide +kernel

theorem laggedArchivedCosts_end (p : Fin 6) :
    (laggedArchivedCosts p).long 192 = (laggedHistoryLong p:ℝ)/1000000000 := by
  simp only [laggedArchivedCosts,LaggedSchedule.long,laggedArchivedStage_end]

theorem laggedFirstGapLowerRuns_of_archived_pointwise {A C H W : ℝ} {d : ℕ}
    (hA : 0 < A) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hgeom : laggedLayerPointwiseInput laggedArchivedCosts A C H W d) : laggedFirstGapLowerRuns :=
  laggedFirstGapLowerRuns_of_pointwise laggedArchivedCosts hA hC hH
    laggedArchivedCosts_valid (fun i => (laggedArchivedCosts_end i).le) hgeom

end Favard
