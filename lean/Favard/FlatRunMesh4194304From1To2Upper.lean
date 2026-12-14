import Favard.FlatRunMesh4194304From1To2UpperData000
import Favard.FlatRunMesh4194304From1To2UpperData001
import Favard.FlatRunMesh4194304From1To2UpperData002
import Favard.FlatRunMesh4194304From1To2UpperData003
import Favard.FlatRunMesh4194304From1To2UpperData004
import Favard.FlatRunMesh4194304From1To2UpperData005
import Favard.FlatRunMesh4194304From1To2UpperData006
import Favard.FlatRunMesh4194304From1To2UpperData007
import Favard.FlatRunMesh4194304From1To2UpperData008
import Favard.FlatRunMesh4194304From1To2UpperData009
import Favard.FlatRunMesh4194304From1To2UpperData010
import Favard.FlatRunMesh4194304From1To2UpperData011
import Favard.FlatRunMesh4194304From1To2UpperData012
import Favard.FlatRunMesh4194304From1To2UpperData013
import Favard.FlatRunMesh4194304From1To2UpperData014
import Favard.FlatRunMesh4194304From1To2UpperData015
import Favard.FlatRunMesh4194304From1To2UpperData016
import Favard.FlatRunMesh4194304From1To2UpperData017
import Favard.FlatRunMesh4194304From1To2UpperData018
import Favard.FlatRunMesh4194304From1To2UpperData019
import Favard.FlatRunMesh4194304From1To2UpperData020
import Favard.FlatRunMesh4194304From1To2UpperData021
import Favard.FlatRunMesh4194304From1To2UpperData022
import Favard.FlatRunMesh4194304From1To2UpperData023
import Favard.FlatRunMesh4194304From1To2UpperData024
import Favard.FlatRunMesh4194304From1To2UpperData025
import Favard.FlatRunMesh4194304From1To2UpperData026
import Favard.FlatRunMesh4194304From1To2UpperData027
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh4194304From1To2Upper
open RunChecks
def row : Row := ⟨4194304,1,2,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 2029976 (.branch 1042021 (.branch 507782 (.branch 161913 (part0) (.branch 329320 (part1) (part2))) (.branch 753566 (.branch 628760 (part3) (part4)) (.branch 924161 (part5) (part6)))) (.branch 1459719 (.branch 1212902 (part7) (.branch 1337345 (part8) (part9))) (.branch 1736201 (.branch 1613728 (part10) (part11)) (.branch 1900576 (part12) (part13))))) (.branch 3179001 (.branch 2498464 (.branch 2195937 (part14) (.branch 2326143 (part15) (part16))) (.branch 2816120 (.branch 2621435 (part17) (part18)) (.branch 2989977 (part19) (part20)))) (.branch 3696129 (.branch 3350560 (part21) (.branch 3506048 (part22) (part23))) (.branch 4016002 (.branch 3850239 (part24) (part25)) (.branch 4188058 (part26) (part27)))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh4194304From1To2Upper
