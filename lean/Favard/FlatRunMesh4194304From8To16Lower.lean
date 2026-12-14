import Favard.FlatRunMesh4194304From8To16LowerData000
import Favard.FlatRunMesh4194304From8To16LowerData001
import Favard.FlatRunMesh4194304From8To16LowerData002
import Favard.FlatRunMesh4194304From8To16LowerData003
import Favard.FlatRunMesh4194304From8To16LowerData004
import Favard.FlatRunMesh4194304From8To16LowerData005
import Favard.FlatRunMesh4194304From8To16LowerData006
import Favard.FlatRunMesh4194304From8To16LowerData007
import Favard.FlatRunMesh4194304From8To16LowerData008
import Favard.FlatRunMesh4194304From8To16LowerData009
import Favard.FlatRunMesh4194304From8To16LowerData010
import Favard.FlatRunMesh4194304From8To16LowerData011
import Favard.FlatRunMesh4194304From8To16LowerData012
import Favard.FlatRunMesh4194304From8To16LowerData013
import Favard.FlatRunMesh4194304From8To16LowerData014
import Favard.FlatRunMesh4194304From8To16LowerData015
import Favard.FlatRunMesh4194304From8To16LowerData016
import Favard.FlatRunMesh4194304From8To16LowerData017
import Favard.FlatRunMesh4194304From8To16LowerData018
import Favard.FlatRunMesh4194304From8To16LowerData019
import Favard.FlatRunMesh4194304From8To16LowerData020
import Favard.FlatRunMesh4194304From8To16LowerData021
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh4194304From8To16Lower
open RunChecks
def row : Row := ⟨4194304,8,16,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 1931750 (.branch 850427 (.branch 456736 (.branch 230918 (part0) (part1)) (.branch 555385 (part2) (.branch 653346 (part3) (part4)))) (.branch 1318910 (.branch 950253 (part5) (.branch 1048191 (part6) (part7))) (.branch 1441672 (part8) (.branch 1736223 (part9) (part10))))) (.branch 3106785 (.branch 2490495 (.branch 2197379 (part11) (part12)) (.branch 2693534 (part13) (.branch 2914400 (part14) (part15)))) (.branch 3792998 (.branch 3309061 (part16) (.branch 3504536 (part17) (part18))) (.branch 3995678 (part19) (.branch 4186592 (part20) (part21)))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh4194304From8To16Lower
