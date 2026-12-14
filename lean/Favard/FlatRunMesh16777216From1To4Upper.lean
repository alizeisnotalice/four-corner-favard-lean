import Favard.FlatRunMesh16777216From1To4UpperData000
import Favard.FlatRunMesh16777216From1To4UpperData001
import Favard.FlatRunMesh16777216From1To4UpperData002
import Favard.FlatRunMesh16777216From1To4UpperData003
import Favard.FlatRunMesh16777216From1To4UpperData004
import Favard.FlatRunMesh16777216From1To4UpperData005
import Favard.FlatRunMesh16777216From1To4UpperData006
import Favard.FlatRunMesh16777216From1To4UpperData007
import Favard.FlatRunMesh16777216From1To4UpperData008
import Favard.FlatRunMesh16777216From1To4UpperData009
import Favard.FlatRunMesh16777216From1To4UpperData010
import Favard.FlatRunMesh16777216From1To4UpperData011
import Favard.FlatRunMesh16777216From1To4UpperData012
import Favard.FlatRunMesh16777216From1To4UpperData013
import Favard.FlatRunMesh16777216From1To4UpperData014
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh16777216From1To4Upper
open RunChecks
def row : Row := ⟨16777216,1,4,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 8807936 (.branch 3768441 (.branch 1017753 (part0) (.branch 2498054 (part1) (part2))) (.branch 5742182 (.branch 4188064 (part3) (part4)) (.branch 8390177 (part5) (part6)))) (.branch 13508193 (.branch 10477569 (.branch 9992603 (part7) (part8)) (.branch 11953790 (part9) (part10))) (.branch 16259075 (.branch 14803360 (part11) (part12)) (.branch 16678521 (part13) (part14))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh16777216From1To4Upper
