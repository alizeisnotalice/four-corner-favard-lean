import Favard.FlatRunMesh4194304From4To8LowerData000
import Favard.FlatRunMesh4194304From4To8LowerData001
import Favard.FlatRunMesh4194304From4To8LowerData002
import Favard.FlatRunMesh4194304From4To8LowerData003
import Favard.FlatRunMesh4194304From4To8LowerData004
import Favard.FlatRunMesh4194304From4To8LowerData005
import Favard.FlatRunMesh4194304From4To8LowerData006
import Favard.FlatRunMesh4194304From4To8LowerData007
import Favard.FlatRunMesh4194304From4To8LowerData008
import Favard.FlatRunMesh4194304From4To8LowerData009
import Favard.FlatRunMesh4194304From4To8LowerData010
import Favard.FlatRunMesh4194304From4To8LowerData011
import Favard.FlatRunMesh4194304From4To8LowerData012
import Favard.FlatRunMesh4194304From4To8LowerData013
import Favard.FlatRunMesh4194304From4To8LowerData014
import Favard.FlatRunMesh4194304From4To8LowerData015
import Favard.FlatRunMesh4194304From4To8LowerData016
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh4194304From4To8Lower
open RunChecks
def row : Row := ⟨4194304,4,8,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 2103681 (.branch 950267 (.branch 622589 (.branch 255590 (part0) (part1)) (.branch 825344 (part2) (part3))) (.branch 1417186 (.branch 1311206 (part4) (part5)) (.branch 1736313 (part6) (part7)))) (.branch 2983450 (.branch 2514975 (.branch 2227814 (part8) (part9)) (.branch 2619895 (part10) (part11))) (.branch 3407369 (.branch 3277304 (part12) (part13)) (.branch 3794535 (part14) (.branch 4064871 (part15) (part16)))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh4194304From4To8Lower
