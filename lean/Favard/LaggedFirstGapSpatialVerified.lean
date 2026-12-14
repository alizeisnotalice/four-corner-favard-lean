import Favard.LaggedInverseCoarse
import Favard.LaggedHistoryFirstGap

/-! The two concrete coarse cells discharge the first-gap spatial hypothesis. -/
noncomputable section
open Set MeasureTheory
namespace Favard

theorem laggedFirstGapSpatialFifth_verified : laggedFirstGapSpatialFifth := by
  intro r hr
  obtain ⟨C,hC,h⟩ := LaggedInverse.inverseFifthEnlarged hr.1 hr.2
  exact ⟨C,hC,fun z hz n => (h z hz n).2⟩

theorem laggedFirstGap_moment_of_runs (hrun : laggedFirstGapLowerRuns) :
    delayedHistoryMomentInput laggedFirstGapLeft laggedFirstGapRight :=
  laggedFirstGap_moment_of_spatial_and_runs laggedFirstGapSpatialFifth_verified hrun

end Favard
