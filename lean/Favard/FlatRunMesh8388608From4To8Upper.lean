import Favard.FlatRunMesh8388608From4To8UpperData000
import Favard.FlatRunMesh8388608From4To8UpperData001
import Favard.FlatRunMesh8388608From4To8UpperData002
import Favard.FlatRunMesh8388608From4To8UpperData003
import Favard.FlatRunMesh8388608From4To8UpperData004
import Favard.FlatRunMesh8388608From4To8UpperData005
import Favard.FlatRunMesh8388608From4To8UpperData006
import Favard.FlatRunMesh8388608From4To8UpperData007
import Favard.FlatRunMesh8388608From4To8UpperData008
import Favard.FlatRunMesh8388608From4To8UpperData009
import Favard.FlatRunMesh8388608From4To8UpperData010
import Favard.FlatRunMesh8388608From4To8UpperData011
import Favard.FlatRunMesh8388608From4To8UpperData012
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh8388608From4To8Upper
open RunChecks
def row : Row := ⟨8388608,4,8,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 3670015 (.branch 1310721 (.branch 524288 (part0) (.branch 1114113 (part1) (part2))) (.branch 1900545 (part3) (.branch 2097153 (part4) (part5)))) (.branch 5832704 (.branch 4441028 (part6) (.branch 5181199 (part7) (part8))) (.branch 7405569 (.branch 6619136 (part9) (part10)) (.branch 8192001 (part11) (part12))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh8388608From4To8Upper
