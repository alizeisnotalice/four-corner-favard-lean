import Favard.FlatRunMesh4194304From8To16UpperData000
import Favard.FlatRunMesh4194304From8To16UpperData001
import Favard.FlatRunMesh4194304From8To16UpperData002
import Favard.FlatRunMesh4194304From8To16UpperData003
import Favard.FlatRunMesh4194304From8To16UpperData004
import Favard.FlatRunMesh4194304From8To16UpperData005
import Favard.FlatRunMesh4194304From8To16UpperData006
import Favard.FlatRunMesh4194304From8To16UpperData007
import Favard.FlatRunMesh4194304From8To16UpperData008
import Favard.FlatRunMesh4194304From8To16UpperData009
import Favard.FlatRunMesh4194304From8To16UpperData010
import Favard.FlatRunMesh4194304From8To16UpperData011
import Favard.FlatRunMesh4194304From8To16UpperData012
import Favard.FlatRunMesh4194304From8To16UpperData013
import Favard.FlatRunMesh4194304From8To16UpperData014
import Favard.FlatRunMesh4194304From8To16UpperData015
import Favard.FlatRunMesh4194304From8To16UpperData016
import Favard.FlatRunMesh4194304From8To16UpperData017
import Favard.FlatRunMesh4194304From8To16UpperData018
import Favard.FlatRunMesh4194304From8To16UpperData019
import Favard.FlatRunMesh4194304From8To16UpperData020
import Favard.FlatRunMesh4194304From8To16UpperData021
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh4194304From8To16Upper
open RunChecks
def row : Row := ⟨4194304,8,16,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 1834909 (.branch 844285 (.branch 452606 (.branch 229888 (part0) (part1)) (.branch 555134 (part2) (.branch 653335 (part3) (part4)))) (.branch 1312287 (.branch 948724 (part5) (.branch 1046543 (part6) (part7))) (.branch 1434088 (part8) (.branch 1728514 (part9) (part10))))) (.branch 3012639 (.branch 2392161 (.branch 2122210 (part11) (part12)) (.branch 2615197 (part13) (.branch 2885242 (part14) (part15)))) (.branch 3676163 (.branch 3278458 (part16) (.branch 3405855 (part17) (part18))) (.branch 3874330 (part19) (.branch 4087907 (part20) (part21)))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh4194304From8To16Upper
