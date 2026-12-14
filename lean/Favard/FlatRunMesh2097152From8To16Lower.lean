import Favard.FlatRunMesh2097152From8To16LowerData000
import Favard.FlatRunMesh2097152From8To16LowerData001
import Favard.FlatRunMesh2097152From8To16LowerData002
import Favard.FlatRunMesh2097152From8To16LowerData003
import Favard.FlatRunMesh2097152From8To16LowerData004
import Favard.FlatRunMesh2097152From8To16LowerData005
import Favard.FlatRunMesh2097152From8To16LowerData006
import Favard.FlatRunMesh2097152From8To16LowerData007
import Favard.FlatRunMesh2097152From8To16LowerData008
import Favard.FlatRunMesh2097152From8To16LowerData009
import Favard.FlatRunMesh2097152From8To16LowerData010
import Favard.FlatRunMesh2097152From8To16LowerData011
import Favard.FlatRunMesh2097152From8To16LowerData012
import Favard.FlatRunMesh2097152From8To16LowerData013
import Favard.FlatRunMesh2097152From8To16LowerData014
import Favard.FlatRunMesh2097152From8To16LowerData015
import Favard.FlatRunMesh2097152From8To16LowerData016
import Favard.FlatRunMesh2097152From8To16LowerData017
import Favard.FlatRunMesh2097152From8To16LowerData018
import Favard.FlatRunMesh2097152From8To16LowerData019
import Favard.FlatRunMesh2097152From8To16LowerData020
import Favard.FlatRunMesh2097152From8To16LowerData021
import Favard.FlatRunMesh2097152From8To16LowerData022
import Favard.FlatRunMesh2097152From8To16LowerData023
import Favard.FlatRunMesh2097152From8To16LowerData024
import Favard.FlatRunMesh2097152From8To16LowerData025
import Favard.FlatRunMesh2097152From8To16LowerData026
import Favard.FlatRunMesh2097152From8To16LowerData027
import Favard.FlatRunMesh2097152From8To16LowerData028
import Favard.FlatRunMesh2097152From8To16LowerData029
import Favard.FlatRunMesh2097152From8To16LowerData030
import Favard.FlatRunMesh2097152From8To16LowerData031
import Favard.FlatRunMesh2097152From8To16LowerData032
import Favard.FlatRunMesh2097152From8To16LowerData033
import Favard.FlatRunMesh2097152From8To16LowerData034
import Favard.FlatRunMesh2097152From8To16LowerData035
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh2097152From8To16Lower
open RunChecks
def row : Row := ⟨2097152,8,16,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 1015751 (.branch 475073 (.branch 265416 (.branch 118734 (.branch 77841 (part0) (part1)) (.branch 192260 (part2) (part3))) (.branch 338951 (.branch 302284 (part4) (part5)) (.branch 388293 (part6) (.branch 437444 (part7) (part8))))) (.branch 707603 (.branch 573184 (.branch 520247 (part9) (part10)) (.branch 656327 (part11) (part12))) (.branch 840451 (.branch 766780 (part13) (part14)) (.branch 901138 (part15) (.branch 954372 (part16) (part17)))))) (.branch 1543230 (.branch 1245954 (.branch 1135421 (.branch 1085680 (part18) (part19)) (.branch 1187068 (part20) (part21))) (.branch 1355970 (.branch 1294527 (part22) (part23)) (.branch 1421070 (part24) (.branch 1481732 (part25) (part26))))) (.branch 1798913 (.branch 1667021 (.branch 1605428 (part27) (part28)) (.branch 1728320 (part29) (part30))) (.branch 1948928 (.branch 1872641 (part31) (part32)) (.branch 2020111 (part33) (.branch 2084046 (part34) (part35))))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh2097152From8To16Lower
