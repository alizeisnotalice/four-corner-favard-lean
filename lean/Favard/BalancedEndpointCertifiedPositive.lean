import Favard.BalancedEndpointRate
import Favard.BalancedPositiveCertArchive

/-! The balanced endpoint reduction with all twenty-seven positive moments supplied. -/
noncomputable section
namespace Favard.BalancedSchedule

theorem endpointPositiveSpatial_verified : EndpointPositiveSpatialInput :=
  BalancedPositiveCert.archivedSpatialMomentTagged17

theorem balancedEndpoint_rate_of_flat_and_outer_fifth
    (hflat₁ : EndpointFlatInput (12287/12289) 1 zone1)
    (hflat₂ : EndpointFlatInput (138221/138259) (12287/12289) zone2)
    (hfifth₂ : EndpointSpatialFifthInput (138221/138259) (12287/12289) (265930/100000)) :
    exteriorRateBound (138221/138259) 1 :=
  balancedEndpoint_rate_of_spatial_certificates hflat₁ hflat₂ endpointPositiveSpatial_verified hfifth₂

end Favard.BalancedSchedule

#print axioms Favard.BalancedSchedule.endpointPositiveSpatial_verified
#print axioms Favard.BalancedSchedule.balancedEndpoint_rate_of_flat_and_outer_fifth
