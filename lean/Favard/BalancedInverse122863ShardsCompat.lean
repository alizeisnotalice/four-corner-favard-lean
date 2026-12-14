import Favard.BalancedInverse122863DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInversePosPacked
import Favard.BalancedInverse122863Edge00Compat
import Favard.BalancedInverse122863Edge01Compat
import Favard.BalancedInverse122863Edge02Compat
import Favard.BalancedInverse122863Edge03Compat
import Favard.BalancedInverse122863Edge04Compat
import Favard.BalancedInverse122863Edge05Compat
import Favard.BalancedInverse122863Edge06Compat
import Favard.BalancedInverse122863Edge07Compat
import Favard.BalancedInverse122863Edge08Compat
import Favard.BalancedInverse122863Edge09Compat
import Favard.BalancedInverse122863Edge10Compat
import Favard.BalancedInverse122863Edge11Compat
import Favard.BalancedInverse122863Edge12Compat
import Favard.BalancedInverse122863Edge13Compat
import Favard.BalancedInverse122863Edge14Compat
import Favard.BalancedInverse122863Edge15Compat
import Favard.BalancedInverse122863Edge16Compat
import Favard.BalancedInverse122863Edge17Compat
import Favard.BalancedInverse122863Edge18Compat
import Favard.BalancedInverse122863Edge19Compat
import Favard.BalancedInverse122863Edge20Compat
import Favard.BalancedInverse122863Edge21Compat
import Favard.BalancedInverse122863Edge22Compat
import Favard.BalancedInverse122863Edge23Compat
import Favard.BalancedInverse122863Edge24Compat
import Favard.BalancedInverse122863Edge25Compat
import Favard.BalancedInverse122863Edge26Compat
import Favard.BalancedInverse122863Edge27Compat
import Favard.BalancedInverse122863Edge28Compat
import Favard.BalancedInverse122863Edge29Compat
import Favard.BalancedInverse122863Edge30Compat
import Favard.BalancedInverse122863Edge31Compat
import Favard.BalancedInverse122863Edge32Compat
import Favard.BalancedInverse122863Edge33Compat
import Favard.BalancedInverse122863Edge34Compat
import Favard.BalancedInverse122863Edge35Compat
import Favard.BalancedInverse122863Edge36Compat
import Favard.BalancedInverse122863Edge37Compat
import Favard.BalancedInverse122863Edge38Compat
import Favard.BalancedInverse122863Edge39Compat
import Favard.BalancedInverse122863Cell00Compat
import Favard.BalancedInverse122863Cell01Compat
import Favard.BalancedInverse122863Cell02Compat
import Favard.BalancedInverse122863Cell03Compat
import Favard.BalancedInverse122863Cell04Compat
import Favard.BalancedInverse122863Cell05Compat
import Favard.BalancedInverse122863Cell06Compat
import Favard.BalancedInverse122863Cell07Compat
import Favard.BalancedInverse122863Cell08Compat
import Favard.BalancedInverse122863Cell09Compat

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem cell122863_checked : Checked cell122863 265930 100000 := by
  refine checkedAt_of_chunkedPacked (r := cell122863) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_ ?_
  · refine posTest_of_packets (M := 10240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_ ?_
    · intro k hk
      have hTest : checkedUniformBlocks (fun j => positiveOrdinates cell122863 (256*j) (min 256 (10240-256*j))) 1 40 := by
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        trivial
      exact checkedUniformBlocks_at (t := fun j => positiveOrdinates cell122863 (256*j) (min 256 (10240-256*j))) hTest (by omega)
    · intro k hk
      have hTest : checkedUniformBlocks (positiveWeights cell122863) 8 40 := by
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        trivial
      change k < 320 at hk
      exact checkedUniformBlocks_at hTest (by omega)
  · intro k hk
    have hTest : checkedUniformBlocks (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ))) 32 40 := by
      refine ⟨?_, cell122863_edge39⟩
      refine ⟨?_, cell122863_edge38⟩
      refine ⟨?_, cell122863_edge37⟩
      refine ⟨?_, cell122863_edge36⟩
      refine ⟨?_, cell122863_edge35⟩
      refine ⟨?_, cell122863_edge34⟩
      refine ⟨?_, cell122863_edge33⟩
      refine ⟨?_, cell122863_edge32⟩
      refine ⟨?_, cell122863_edge31⟩
      refine ⟨?_, cell122863_edge30⟩
      refine ⟨?_, cell122863_edge29⟩
      refine ⟨?_, cell122863_edge28⟩
      refine ⟨?_, cell122863_edge27⟩
      refine ⟨?_, cell122863_edge26⟩
      refine ⟨?_, cell122863_edge25⟩
      refine ⟨?_, cell122863_edge24⟩
      refine ⟨?_, cell122863_edge23⟩
      refine ⟨?_, cell122863_edge22⟩
      refine ⟨?_, cell122863_edge21⟩
      refine ⟨?_, cell122863_edge20⟩
      refine ⟨?_, cell122863_edge19⟩
      refine ⟨?_, cell122863_edge18⟩
      refine ⟨?_, cell122863_edge17⟩
      refine ⟨?_, cell122863_edge16⟩
      refine ⟨?_, cell122863_edge15⟩
      refine ⟨?_, cell122863_edge14⟩
      refine ⟨?_, cell122863_edge13⟩
      refine ⟨?_, cell122863_edge12⟩
      refine ⟨?_, cell122863_edge11⟩
      refine ⟨?_, cell122863_edge10⟩
      refine ⟨?_, cell122863_edge09⟩
      refine ⟨?_, cell122863_edge08⟩
      refine ⟨?_, cell122863_edge07⟩
      refine ⟨?_, cell122863_edge06⟩
      refine ⟨?_, cell122863_edge05⟩
      refine ⟨?_, cell122863_edge04⟩
      refine ⟨?_, cell122863_edge03⟩
      refine ⟨?_, cell122863_edge02⟩
      refine ⟨?_, cell122863_edge01⟩
      refine ⟨?_, cell122863_edge00⟩
      trivial
    change k < 1280 at hk
    exact checkedUniformBlocks_at (t := (fun k => edgeVecGathered cell122863 256 (256*(k:ℤ)))) hTest (by omega)
  · intro k hk
    have hTest : checkedUniformBlocks (fun k => cellVecChunked cell122863 256 (256*(k:ℤ)) 265930 100000) 32 10 := by
      refine ⟨?_, cell122863_cell09⟩
      refine ⟨?_, cell122863_cell08⟩
      refine ⟨?_, cell122863_cell07⟩
      refine ⟨?_, cell122863_cell06⟩
      refine ⟨?_, cell122863_cell05⟩
      refine ⟨?_, cell122863_cell04⟩
      refine ⟨?_, cell122863_cell03⟩
      refine ⟨?_, cell122863_cell02⟩
      refine ⟨?_, cell122863_cell01⟩
      refine ⟨?_, cell122863_cell00⟩
      trivial
    change k < 320 at hk
    exact checkedUniformBlocks_at (t := (fun k => cellVecChunked cell122863 256 (256*(k:ℤ)) 265930 100000)) hTest (by omega)
#print axioms cell122863_checked
end Favard.BalancedEndpointInverse
