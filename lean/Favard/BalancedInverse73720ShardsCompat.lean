import Favard.BalancedInverse73720DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInversePosPacked
import Favard.BalancedInverse73720Edge00Compat
import Favard.BalancedInverse73720Edge01Compat
import Favard.BalancedInverse73720Edge02Compat
import Favard.BalancedInverse73720Edge03Compat
import Favard.BalancedInverse73720Edge04Compat
import Favard.BalancedInverse73720Edge05Compat
import Favard.BalancedInverse73720Edge06Compat
import Favard.BalancedInverse73720Edge07Compat
import Favard.BalancedInverse73720Edge08Compat
import Favard.BalancedInverse73720Edge09Compat
import Favard.BalancedInverse73720Edge10Compat
import Favard.BalancedInverse73720Edge11Compat
import Favard.BalancedInverse73720Edge12Compat
import Favard.BalancedInverse73720Edge13Compat
import Favard.BalancedInverse73720Edge14Compat
import Favard.BalancedInverse73720Edge15Compat
import Favard.BalancedInverse73720Edge16Compat
import Favard.BalancedInverse73720Edge17Compat
import Favard.BalancedInverse73720Edge18Compat
import Favard.BalancedInverse73720Edge19Compat
import Favard.BalancedInverse73720Edge20Compat
import Favard.BalancedInverse73720Edge21Compat
import Favard.BalancedInverse73720Edge22Compat
import Favard.BalancedInverse73720Edge23Compat
import Favard.BalancedInverse73720Cell00Compat
import Favard.BalancedInverse73720Cell01Compat
import Favard.BalancedInverse73720Cell02Compat
import Favard.BalancedInverse73720Cell03Compat
import Favard.BalancedInverse73720Cell04Compat
import Favard.BalancedInverse73720Cell05Compat

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem cell73720_checked : Checked cell73720 265930 100000 := by
  refine checkedAt_of_unitPacked (r := cell73720) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_ ?_
  · refine posTest_of_packets (M := 49152) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_ ?_
    · intro k hk
      have hTest : checkedUniformBlocks (fun j => positiveOrdinates cell73720 (256*j) (min 256 (49152-256*j))) 1 192 := by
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
      exact checkedUniformBlocks_at (t := fun j => positiveOrdinates cell73720 (256*j) (min 256 (49152-256*j))) hTest (by omega)
    · intro k hk
      have hTest : checkedUniformBlocks (positiveWeights cell73720) 8 24 := by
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
      change k < 192 at hk
      exact checkedUniformBlocks_at hTest (by omega)
  · intro k hk
    have hTest : checkedUniformBlocks (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ))) 32 24 := by
      refine ⟨?_, cell73720_edge23⟩
      refine ⟨?_, cell73720_edge22⟩
      refine ⟨?_, cell73720_edge21⟩
      refine ⟨?_, cell73720_edge20⟩
      refine ⟨?_, cell73720_edge19⟩
      refine ⟨?_, cell73720_edge18⟩
      refine ⟨?_, cell73720_edge17⟩
      refine ⟨?_, cell73720_edge16⟩
      refine ⟨?_, cell73720_edge15⟩
      refine ⟨?_, cell73720_edge14⟩
      refine ⟨?_, cell73720_edge13⟩
      refine ⟨?_, cell73720_edge12⟩
      refine ⟨?_, cell73720_edge11⟩
      refine ⟨?_, cell73720_edge10⟩
      refine ⟨?_, cell73720_edge09⟩
      refine ⟨?_, cell73720_edge08⟩
      refine ⟨?_, cell73720_edge07⟩
      refine ⟨?_, cell73720_edge06⟩
      refine ⟨?_, cell73720_edge05⟩
      refine ⟨?_, cell73720_edge04⟩
      refine ⟨?_, cell73720_edge03⟩
      refine ⟨?_, cell73720_edge02⟩
      refine ⟨?_, cell73720_edge01⟩
      refine ⟨?_, cell73720_edge00⟩
      trivial
    change k < 768 at hk
    exact checkedUniformBlocks_at (t := (fun k => edgeVecUnit cell73720 256 (256*(k:ℤ)))) hTest (by omega)
  · intro k hk
    have hTest : checkedUniformBlocks (fun k => cellVecChunked cell73720 256 (256*(k:ℤ)) 265930 100000) 32 6 := by
      refine ⟨?_, cell73720_cell05⟩
      refine ⟨?_, cell73720_cell04⟩
      refine ⟨?_, cell73720_cell03⟩
      refine ⟨?_, cell73720_cell02⟩
      refine ⟨?_, cell73720_cell01⟩
      refine ⟨?_, cell73720_cell00⟩
      trivial
    change k < 192 at hk
    exact checkedUniformBlocks_at (t := (fun k => cellVecChunked cell73720 256 (256*(k:ℤ)) 265930 100000)) hTest (by omega)
#print axioms cell73720_checked
end Favard.BalancedEndpointInverse
