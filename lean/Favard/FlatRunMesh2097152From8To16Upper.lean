import Favard.FlatRunMesh2097152From8To16UpperData000
import Favard.FlatRunMesh2097152From8To16UpperData001
import Favard.FlatRunMesh2097152From8To16UpperData002
import Favard.FlatRunMesh2097152From8To16UpperData003
import Favard.FlatRunMesh2097152From8To16UpperData004
import Favard.FlatRunMesh2097152From8To16UpperData005
import Favard.FlatRunMesh2097152From8To16UpperData006
import Favard.FlatRunMesh2097152From8To16UpperData007
import Favard.FlatRunMesh2097152From8To16UpperData008
import Favard.FlatRunMesh2097152From8To16UpperData009
import Favard.FlatRunMesh2097152From8To16UpperData010
import Favard.FlatRunMesh2097152From8To16UpperData011
import Favard.FlatRunMesh2097152From8To16UpperData012
import Favard.FlatRunMesh2097152From8To16UpperData013
import Favard.FlatRunMesh2097152From8To16UpperData014
import Favard.FlatRunMesh2097152From8To16UpperData015
import Favard.FlatRunMesh2097152From8To16UpperData016
import Favard.FlatRunMesh2097152From8To16UpperData017
import Favard.FlatRunMesh2097152From8To16UpperData018
import Favard.FlatRunMesh2097152From8To16UpperData019
import Favard.FlatRunMesh2097152From8To16UpperData020
import Favard.FlatRunMesh2097152From8To16UpperData021
import Favard.FlatRunMesh2097152From8To16UpperData022
import Favard.FlatRunMesh2097152From8To16UpperData023
import Favard.FlatRunMesh2097152From8To16UpperData024
import Favard.FlatRunMesh2097152From8To16UpperData025
import Favard.FlatRunMesh2097152From8To16UpperData026
import Favard.FlatRunMesh2097152From8To16UpperData027
import Favard.FlatRunMesh2097152From8To16UpperData028
import Favard.FlatRunMesh2097152From8To16UpperData029
import Favard.FlatRunMesh2097152From8To16UpperData030
import Favard.FlatRunMesh2097152From8To16UpperData031
import Favard.FlatRunMesh2097152From8To16UpperData032
import Favard.FlatRunMesh2097152From8To16UpperData033
import Favard.FlatRunMesh2097152From8To16UpperData034
import Favard.FlatRunMesh2097152From8To16UpperData035
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh2097152From8To16Upper
open RunChecks
def row : Row := ⟨2097152,8,16,330,0,0⟩
noncomputable def profile : RunProfile :=
  .branch 1015620 (.branch 474943 (.branch 265472 (.branch 118783 (.branch 77877 (part0) (part1)) (.branch 200909 (part2) (part3))) (.branch 339136 (.branch 302855 (part4) (part5)) (.branch 388337 (part6) (.branch 437445 (part7) (part8))))) (.branch 707591 (.branch 573184 (.branch 520239 (part9) (part10)) (.branch 656317 (part11) (part12))) (.branch 840498 (.branch 766780 (part13) (part14)) (.branch 901171 (part15) (.branch 962571 (part16) (part17)))))) (.branch 1543371 (.branch 1246148 (.branch 1135568 (.branch 1086215 (part18) (part19)) (.branch 1187825 (part20) (part21))) (.branch 1356034 (.branch 1295106 (part22) (part23)) (.branch 1421308 (part24) (.branch 1481790 (part25) (part26))))) (.branch 1798399 (.branch 1667056 (.branch 1605570 (part27) (part28)) (.branch 1728308 (part29) (part30))) (.branch 1948914 (.branch 1872111 (part31) (part32)) (.branch 2019572 (part33) (.branch 2083893 (part34) (part35))))))
noncomputable def v (i : Nat) : Nat := profile.at i
noncomputable def signedProfile : RunProfile := edgeProfile row.R profile
theorem edge_eq (i : Int) : edge row.R v i = signedProfile.at i := edgeProfile_at row.R profile i
end Favard.BalancedRows.FlatRunMesh2097152From8To16Upper
