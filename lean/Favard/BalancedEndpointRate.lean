import Favard.BalancedEndpointApplication
import Favard.ExteriorFamilies

/-! An exterior rate bound for the complete balanced endpoint interval. -/
noncomputable section
namespace Favard.BalancedSchedule

/-- The balanced endpoint reduction uses the full-zone flat tests, the
positive spatial rows and the remaining outer-zone inverse fifth rows. -/
theorem balancedEndpoint_rate_of_spatial_certificates
    (hflat₁ : EndpointFlatInput (12287/12289) 1 zone1)
    (hflat₂ : EndpointFlatInput (138221/138259) (12287/12289) zone2)
    (hpositive : EndpointPositiveSpatialInput)
    (hfifth₂ : EndpointSpatialFifthInput (138221/138259) (12287/12289) (265930/100000)) :
    exteriorRateBound (138221/138259) 1 :=
  exterior_rate_of_history (by norm_num) (by norm_num) le_rfl
    (balancedEndpoint_moment_of_spatial_certificates hflat₁ hflat₂ hpositive hfifth₂)

end Favard.BalancedSchedule

#print axioms Favard.BalancedSchedule.balancedEndpoint_rate_of_spatial_certificates
