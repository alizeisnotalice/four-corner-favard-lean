import Favard.Power17J2Complete
import Favard.Power17J2RateGlue

namespace Favard.Power17J2Rate

theorem spatialInput : refinedSpatialInverseInput (45989/46171) (6899/6925) :=
  Power17J2RateGlue.spatialOfInterval Power17J2Complete.inverseMoment

theorem exteriorRate : exteriorRateBound (45989/46171) (6899/6925) :=
  refined_gap_two_rate_of_spatial spatialInput

#print axioms spatialInput
#print axioms exteriorRate

end Favard.Power17J2Rate
