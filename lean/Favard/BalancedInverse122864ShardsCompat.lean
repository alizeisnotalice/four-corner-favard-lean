import Favard.BalancedInverse122864DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInversePosPacked
import Favard.BalancedInverse122864Edge00Compat
import Favard.BalancedInverse122864Edge01Compat
import Favard.BalancedInverse122864Edge02Compat
import Favard.BalancedInverse122864Edge03Compat
import Favard.BalancedInverse122864Edge04Compat
import Favard.BalancedInverse122864Edge05Compat
import Favard.BalancedInverse122864Edge06Compat
import Favard.BalancedInverse122864Edge07Compat
import Favard.BalancedInverse122864Edge08Compat
import Favard.BalancedInverse122864Edge09Compat
import Favard.BalancedInverse122864Edge10Compat
import Favard.BalancedInverse122864Edge11Compat
import Favard.BalancedInverse122864Edge12Compat
import Favard.BalancedInverse122864Edge13Compat
import Favard.BalancedInverse122864Edge14Compat
import Favard.BalancedInverse122864Edge15Compat
import Favard.BalancedInverse122864Edge16Compat
import Favard.BalancedInverse122864Edge17Compat
import Favard.BalancedInverse122864Edge18Compat
import Favard.BalancedInverse122864Edge19Compat
import Favard.BalancedInverse122864Edge20Compat
import Favard.BalancedInverse122864Edge21Compat
import Favard.BalancedInverse122864Edge22Compat
import Favard.BalancedInverse122864Edge23Compat
import Favard.BalancedInverse122864Edge24Compat
import Favard.BalancedInverse122864Edge25Compat
import Favard.BalancedInverse122864Edge26Compat
import Favard.BalancedInverse122864Edge27Compat
import Favard.BalancedInverse122864Edge28Compat
import Favard.BalancedInverse122864Edge29Compat
import Favard.BalancedInverse122864Edge30Compat
import Favard.BalancedInverse122864Edge31Compat
import Favard.BalancedInverse122864Edge32Compat
import Favard.BalancedInverse122864Edge33Compat
import Favard.BalancedInverse122864Edge34Compat
import Favard.BalancedInverse122864Edge35Compat
import Favard.BalancedInverse122864Edge36Compat
import Favard.BalancedInverse122864Edge37Compat
import Favard.BalancedInverse122864Edge38Compat
import Favard.BalancedInverse122864Edge39Compat
import Favard.BalancedInverse122864Cell00Compat
import Favard.BalancedInverse122864Cell01Compat
import Favard.BalancedInverse122864Cell02Compat
import Favard.BalancedInverse122864Cell03Compat
import Favard.BalancedInverse122864Cell04Compat
import Favard.BalancedInverse122864Cell05Compat
import Favard.BalancedInverse122864Cell06Compat
import Favard.BalancedInverse122864Cell07Compat
import Favard.BalancedInverse122864Cell08Compat
import Favard.BalancedInverse122864Cell09Compat

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem cell122864_checked : Checked cell122864 265930 100000 := by
  refine checkedAt_of_chunkedPacked (r := cell122864) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_ ?_
  · refine posTest_of_packets (M := 10240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_ ?_
    · intro k hk
      have hTest : checkedUniformBlocks (fun j => positiveOrdinates cell122864 (256*j) (min 256 (10240-256*j))) 1 40 := by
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
      exact checkedUniformBlocks_at (t := fun j => positiveOrdinates cell122864 (256*j) (min 256 (10240-256*j))) hTest (by omega)
    · intro k hk
      have hTest : checkedUniformBlocks (positiveWeights cell122864) 8 40 := by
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
    have hTest : checkedUniformBlocks (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ))) 32 40 := by
      refine ⟨?_, cell122864_edge39⟩
      refine ⟨?_, cell122864_edge38⟩
      refine ⟨?_, cell122864_edge37⟩
      refine ⟨?_, cell122864_edge36⟩
      refine ⟨?_, cell122864_edge35⟩
      refine ⟨?_, cell122864_edge34⟩
      refine ⟨?_, cell122864_edge33⟩
      refine ⟨?_, cell122864_edge32⟩
      refine ⟨?_, cell122864_edge31⟩
      refine ⟨?_, cell122864_edge30⟩
      refine ⟨?_, cell122864_edge29⟩
      refine ⟨?_, cell122864_edge28⟩
      refine ⟨?_, cell122864_edge27⟩
      refine ⟨?_, cell122864_edge26⟩
      refine ⟨?_, cell122864_edge25⟩
      refine ⟨?_, cell122864_edge24⟩
      refine ⟨?_, cell122864_edge23⟩
      refine ⟨?_, cell122864_edge22⟩
      refine ⟨?_, cell122864_edge21⟩
      refine ⟨?_, cell122864_edge20⟩
      refine ⟨?_, cell122864_edge19⟩
      refine ⟨?_, cell122864_edge18⟩
      refine ⟨?_, cell122864_edge17⟩
      refine ⟨?_, cell122864_edge16⟩
      refine ⟨?_, cell122864_edge15⟩
      refine ⟨?_, cell122864_edge14⟩
      refine ⟨?_, cell122864_edge13⟩
      refine ⟨?_, cell122864_edge12⟩
      refine ⟨?_, cell122864_edge11⟩
      refine ⟨?_, cell122864_edge10⟩
      refine ⟨?_, cell122864_edge09⟩
      refine ⟨?_, cell122864_edge08⟩
      refine ⟨?_, cell122864_edge07⟩
      refine ⟨?_, cell122864_edge06⟩
      refine ⟨?_, cell122864_edge05⟩
      refine ⟨?_, cell122864_edge04⟩
      refine ⟨?_, cell122864_edge03⟩
      refine ⟨?_, cell122864_edge02⟩
      refine ⟨?_, cell122864_edge01⟩
      refine ⟨?_, cell122864_edge00⟩
      trivial
    change k < 1280 at hk
    exact checkedUniformBlocks_at (t := (fun k => edgeVecGathered cell122864 256 (256*(k:ℤ)))) hTest (by omega)
  · intro k hk
    have hTest : checkedUniformBlocks (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000) 32 10 := by
      refine ⟨?_, cell122864_cell09⟩
      refine ⟨?_, cell122864_cell08⟩
      refine ⟨?_, cell122864_cell07⟩
      refine ⟨?_, cell122864_cell06⟩
      refine ⟨?_, cell122864_cell05⟩
      refine ⟨?_, cell122864_cell04⟩
      refine ⟨?_, cell122864_cell03⟩
      refine ⟨?_, cell122864_cell02⟩
      refine ⟨?_, cell122864_cell01⟩
      refine ⟨?_, cell122864_cell00⟩
      trivial
    change k < 320 at hk
    exact checkedUniformBlocks_at (t := (fun k => cellVecChunked cell122864 256 (256*(k:ℤ)) 265930 100000)) hTest (by omega)
#print axioms cell122864_checked
end Favard.BalancedEndpointInverse
