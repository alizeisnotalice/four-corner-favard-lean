import Favard.FlatRunMesh4194304From1To2LowerData000
import Favard.FlatRunMesh4194304From1To2LowerData001
import Favard.FlatRunMesh4194304From1To2LowerData002
import Favard.FlatRunMesh4194304From1To2LowerData003
import Favard.FlatRunMesh4194304From1To2LowerData004
import Favard.FlatRunMesh4194304From1To2LowerData005
import Favard.FlatRunMesh4194304From1To2LowerData006
import Favard.FlatRunMesh4194304From1To2LowerData007
import Favard.FlatRunMesh4194304From1To2LowerData008
import Favard.FlatRunMesh4194304From1To2LowerData009
import Favard.FlatRunMesh4194304From1To2LowerData010
import Favard.FlatRunMesh4194304From1To2LowerData011
import Favard.FlatRunMesh4194304From1To2LowerData012
import Favard.FlatRunMesh4194304From1To2LowerData013
import Favard.FlatRunMesh4194304From1To2LowerData014
import Favard.FlatRunMesh4194304From1To2LowerData015
import Favard.FlatRunMesh4194304From1To2LowerData016
import Favard.FlatRunMesh4194304From1To2LowerData017
import Favard.FlatRunMesh4194304From1To2LowerData018
import Favard.FlatRunMesh4194304From1To2LowerData019
import Favard.FlatRunMesh4194304From1To2LowerData020
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh4194304From1To2Lower
open RunChecks
def row : Row := ⟨4194304,1,2,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 1834886 (.branch 991264 (.branch 434078 (.branch 231320 (part0) (part1)) (.branch 623079 (part2) (.branch 772089 (part3) (part4)))) (.branch 1341832 (.branch 1146760 (part5) (part6)) (.branch 1515039 (part7) (.branch 1711738 (part8) (part9))))) (.branch 2891767 (.branch 2276895 (.branch 2098813 (part10) (part11)) (.branch 2496615 (part12) (.branch 2687384 (part13) (part14)))) (.branch 3579423 (.branch 3111326 (part15) (.branch 3375104 (part16) (part17))) (.branch 3799063 (part18) (.branch 4044801 (part19) (part20)))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh4194304From1To2Lower
