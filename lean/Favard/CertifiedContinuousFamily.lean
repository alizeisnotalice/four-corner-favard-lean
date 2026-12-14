import Favard.ExteriorFamilies
import Favard.SplineRangeGrowth

/-! The original continuous growth certificates, on all rows of the cover. -/
namespace Favard

theorem continuousRowGrowth_actual : continuousRowGrowth := by
  intro b i n lo hi hr t ht ht' hrow m l
  exact cover_continuous_growth b hr ht ht' hrow m l

end Favard
