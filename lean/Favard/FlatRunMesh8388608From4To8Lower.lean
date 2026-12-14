import Favard.FlatRunMesh8388608From4To8LowerData000
import Favard.FlatRunMesh8388608From4To8LowerData001
import Favard.FlatRunMesh8388608From4To8LowerData002
import Favard.FlatRunMesh8388608From4To8LowerData003
import Favard.FlatRunMesh8388608From4To8LowerData004
import Favard.FlatRunMesh8388608From4To8LowerData005
import Favard.FlatRunMesh8388608From4To8LowerData006
import Favard.FlatRunMesh8388608From4To8LowerData007
import Favard.FlatRunMesh8388608From4To8LowerData008
import Favard.FlatRunMesh8388608From4To8LowerData009
import Favard.FlatRunMesh8388608From4To8LowerData010
import Favard.FlatRunMesh8388608From4To8LowerData011
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh8388608From4To8Lower
open RunChecks
def row : Row := ⟨8388608,4,8,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 4391680 (.branch 1884364 (.branch 1097932 (part0) (.branch 1294540 (part1) (part2))) (.branch 2080972 (part3) (.branch 3411139 (part4) (part5)))) (.branch 6569788 (.branch 5042225 (part6) (.branch 5783356 (part7) (part8))) (.branch 7404784 (part9) (.branch 8388415 (part10) (part11))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh8388608From4To8Lower
