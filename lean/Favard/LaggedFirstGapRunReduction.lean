import Favard.ExteriorFamilies
import Favard.LaggedFirstGapSpatialVerified
import Favard.LaggedRunSchedule
import Favard.LaggedScheduleEndpoint
import Favard.LaggedCoarsePositiveUpperVerified
import Favard.LaggedRunAngularComplete
import Favard.LaggedFourierEnergy

/-! The first-gap exterior rate from the actual archived lower-run geometry. -/
namespace Favard

theorem laggedFirstGap_rate_of_lower_runs (hrun : laggedFirstGapLowerRuns) :
    exteriorRateBound laggedFirstGapLeft laggedFirstGapRight :=
  exterior_rate_of_history (by norm_num) (by norm_num) (by norm_num)
    (laggedFirstGap_moment_of_runs hrun)

theorem laggedFirstGap_rate_of_late (hlate : laggedAssemblyLateInput) :
    exteriorRateBound laggedFirstGapLeft laggedFirstGapRight :=
  laggedFirstGap_rate_of_lower_runs (laggedFirstGapLowerRuns_of_late hlate)

theorem laggedFirstGap_rate_of_space (hspace : LaggedLateSpaceBound) :
    exteriorRateBound laggedFirstGapLeft laggedFirstGapRight :=
  laggedFirstGap_rate_of_late (laggedAssemblyLateInput_of_space hspace)

theorem laggedFirstGap_rate_actual :
    exteriorRateBound (14809/19751) (118511/157969) :=
  laggedFirstGap_rate_of_space lagged_space_energy_bound

theorem laggedFirstGap_rate_of_archived_pointwise {A C H W : ℝ} {d : ℕ}
    (hA : 0 < A) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hgeom : laggedLayerPointwiseInput laggedArchivedCosts A C H W d) :
    exteriorRateBound (14809/19751) (118511/157969) :=
  laggedFirstGap_rate_of_lower_runs
    (laggedFirstGapLowerRuns_of_archived_pointwise hA hC hH hgeom)

end Favard
