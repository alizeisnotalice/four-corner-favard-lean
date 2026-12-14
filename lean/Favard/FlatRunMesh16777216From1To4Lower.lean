import Favard.FlatRunMesh16777216From1To4LowerData000
import Favard.FlatRunMesh16777216From1To4LowerData001
import Favard.FlatRunMesh16777216From1To4LowerData002
import Favard.FlatRunMesh16777216From1To4LowerData003
import Favard.FlatRunMesh16777216From1To4LowerData004
import Favard.FlatRunMesh16777216From1To4LowerData005
import Favard.FlatRunMesh16777216From1To4LowerData006
import Favard.FlatRunMesh16777216From1To4LowerData007
import Favard.FlatRunMesh16777216From1To4LowerData008
import Favard.FlatRunMesh16777216From1To4LowerData009
import Favard.FlatRunMesh16777216From1To4LowerData010
import Favard.FlatRunMesh16777216From1To4LowerData011
import Favard.FlatRunMesh16777216From1To4LowerData012
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh16777216From1To4Lower
open RunChecks
def row : Row := ⟨16777216,1,4,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 8511878 (.branch 3776024 (.branch 2097279 (part0) (.branch 2516962 (part1) (part2))) (.branch 5273602 (part3) (.branch 6920696 (part4) (part5)))) (.branch 11928040 (.branch 9961569 (part6) (.branch 10381310 (part7) (part8))) (.branch 15079544 (.branch 13502056 (part9) (part10)) (.branch 16652408 (part11) (part12))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh16777216From1To4Lower
