import Favard.BalancedInverse73721DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInversePosPacked
import Favard.BalancedInverse73721Edge00Compat
import Favard.BalancedInverse73721Edge01Compat
import Favard.BalancedInverse73721Edge02Compat
import Favard.BalancedInverse73721Edge03Compat
import Favard.BalancedInverse73721Edge04Compat
import Favard.BalancedInverse73721Edge05Compat
import Favard.BalancedInverse73721Edge06Compat
import Favard.BalancedInverse73721Edge07Compat
import Favard.BalancedInverse73721Edge08Compat
import Favard.BalancedInverse73721Edge09Compat
import Favard.BalancedInverse73721Edge10Compat
import Favard.BalancedInverse73721Edge11Compat
import Favard.BalancedInverse73721Edge12Compat
import Favard.BalancedInverse73721Edge13Compat
import Favard.BalancedInverse73721Edge14Compat
import Favard.BalancedInverse73721Edge15Compat
import Favard.BalancedInverse73721Edge16Compat
import Favard.BalancedInverse73721Edge17Compat
import Favard.BalancedInverse73721Edge18Compat
import Favard.BalancedInverse73721Edge19Compat
import Favard.BalancedInverse73721Edge20Compat
import Favard.BalancedInverse73721Edge21Compat
import Favard.BalancedInverse73721Edge22Compat
import Favard.BalancedInverse73721Edge23Compat
import Favard.BalancedInverse73721Cell00Compat
import Favard.BalancedInverse73721Cell01Compat
import Favard.BalancedInverse73721Cell02Compat
import Favard.BalancedInverse73721Cell03Compat
import Favard.BalancedInverse73721Cell04Compat
import Favard.BalancedInverse73721Cell05Compat

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem cell73721_checked : Checked cell73721 265930 100000 := by
  refine checkedAt_of_chunkedPacked (r := cell73721) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_ ?_
  · refine posTest_of_packets (M := 24576) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_ ?_
    · intro k hk
      have hTest : checkedUniformBlocks (fun j => positiveOrdinates cell73721 (256*j) (min 256 (24576-256*j))) 1 96 := by
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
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
      exact checkedUniformBlocks_at (t := fun j => positiveOrdinates cell73721 (256*j) (min 256 (24576-256*j))) hTest (by omega)
    · intro k hk
      have hTest : checkedUniformBlocks (positiveWeights cell73721) 8 24 := by
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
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
    have hTest : checkedUniformBlocks (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ))) 32 24 := by
      refine ⟨?_, cell73721_edge23⟩
      refine ⟨?_, cell73721_edge22⟩
      refine ⟨?_, cell73721_edge21⟩
      refine ⟨?_, cell73721_edge20⟩
      refine ⟨?_, cell73721_edge19⟩
      refine ⟨?_, cell73721_edge18⟩
      refine ⟨?_, cell73721_edge17⟩
      refine ⟨?_, cell73721_edge16⟩
      refine ⟨?_, cell73721_edge15⟩
      refine ⟨?_, cell73721_edge14⟩
      refine ⟨?_, cell73721_edge13⟩
      refine ⟨?_, cell73721_edge12⟩
      refine ⟨?_, cell73721_edge11⟩
      refine ⟨?_, cell73721_edge10⟩
      refine ⟨?_, cell73721_edge09⟩
      refine ⟨?_, cell73721_edge08⟩
      refine ⟨?_, cell73721_edge07⟩
      refine ⟨?_, cell73721_edge06⟩
      refine ⟨?_, cell73721_edge05⟩
      refine ⟨?_, cell73721_edge04⟩
      refine ⟨?_, cell73721_edge03⟩
      refine ⟨?_, cell73721_edge02⟩
      refine ⟨?_, cell73721_edge01⟩
      refine ⟨?_, cell73721_edge00⟩
      trivial
    change k < 768 at hk
    exact checkedUniformBlocks_at (t := (fun k => edgeVecGathered cell73721 256 (256*(k:ℤ)))) hTest (by omega)
  · intro k hk
    have hTest : checkedUniformBlocks (fun k => cellVecChunked cell73721 256 (256*(k:ℤ)) 265930 100000) 32 6 := by
      refine ⟨?_, cell73721_cell05⟩
      refine ⟨?_, cell73721_cell04⟩
      refine ⟨?_, cell73721_cell03⟩
      refine ⟨?_, cell73721_cell02⟩
      refine ⟨?_, cell73721_cell01⟩
      refine ⟨?_, cell73721_cell00⟩
      trivial
    change k < 192 at hk
    exact checkedUniformBlocks_at (t := (fun k => cellVecChunked cell73721 256 (256*(k:ℤ)) 265930 100000)) hTest (by omega)
#print axioms cell73721_checked
end Favard.BalancedEndpointInverse
