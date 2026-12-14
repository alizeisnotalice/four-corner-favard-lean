import Favard.FlatRunMesh4194304From4To8UpperData000
import Favard.FlatRunMesh4194304From4To8UpperData001
import Favard.FlatRunMesh4194304From4To8UpperData002
import Favard.FlatRunMesh4194304From4To8UpperData003
import Favard.FlatRunMesh4194304From4To8UpperData004
import Favard.FlatRunMesh4194304From4To8UpperData005
import Favard.FlatRunMesh4194304From4To8UpperData006
import Favard.FlatRunMesh4194304From4To8UpperData007
import Favard.FlatRunMesh4194304From4To8UpperData008
import Favard.FlatRunMesh4194304From4To8UpperData009
import Favard.FlatRunMesh4194304From4To8UpperData010
import Favard.FlatRunMesh4194304From4To8UpperData011
import Favard.FlatRunMesh4194304From4To8UpperData012
import Favard.FlatRunMesh4194304From4To8UpperData013
import Favard.FlatRunMesh4194304From4To8UpperData014
import Favard.FlatRunMesh4194304From4To8UpperData015
import Favard.FlatRunMesh4194304From4To8UpperData016
import Favard.FlatRunMesh4194304From4To8UpperData017
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh4194304From4To8Upper
open RunChecks
def row : Row := ⟨4194304,4,8,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 2220138 (.branch 948252 (.branch 557025 (.branch 255517 (part0) (part1)) (.branch 745959 (part2) (part3))) (.branch 1410654 (.branch 1047008 (part4) (part5)) (.branch 1728924 (part6) (.branch 1834902 (part7) (part8))))) (.branch 3013023 (.branch 2595303 (.branch 2490395 (part9) (part10)) (.branch 2883992 (part11) (part12))) (.branch 3499648 (.branch 3301496 (part13) (part14)) (.branch 3799433 (part15) (.branch 4070914 (part16) (part17)))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh4194304From4To8Upper
