import Favard.BalancedInverse73719DataCompat
import Favard.BalancedEndpointInversePacked
import Favard.BalancedEndpointInversePosPacked
import Favard.BalancedInverse73719Edge00Compat
import Favard.BalancedInverse73719Edge01Compat
import Favard.BalancedInverse73719Edge02Compat
import Favard.BalancedInverse73719Edge03Compat
import Favard.BalancedInverse73719Edge04Compat
import Favard.BalancedInverse73719Edge05Compat
import Favard.BalancedInverse73719Edge06Compat
import Favard.BalancedInverse73719Edge07Compat
import Favard.BalancedInverse73719Edge08Compat
import Favard.BalancedInverse73719Edge09Compat
import Favard.BalancedInverse73719Edge10Compat
import Favard.BalancedInverse73719Edge11Compat
import Favard.BalancedInverse73719Edge12Compat
import Favard.BalancedInverse73719Edge13Compat
import Favard.BalancedInverse73719Edge14Compat
import Favard.BalancedInverse73719Edge15Compat
import Favard.BalancedInverse73719Edge16Compat
import Favard.BalancedInverse73719Edge17Compat
import Favard.BalancedInverse73719Edge18Compat
import Favard.BalancedInverse73719Edge19Compat
import Favard.BalancedInverse73719Edge20Compat
import Favard.BalancedInverse73719Edge21Compat
import Favard.BalancedInverse73719Edge22Compat
import Favard.BalancedInverse73719Edge23Compat
import Favard.BalancedInverse73719Cell00Compat
import Favard.BalancedInverse73719Cell01Compat
import Favard.BalancedInverse73719Cell02Compat
import Favard.BalancedInverse73719Cell03Compat
import Favard.BalancedInverse73719Cell04Compat
import Favard.BalancedInverse73719Cell05Compat

namespace Favard.BalancedEndpointInverse
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem cell73719_checked : Checked cell73719 265930 100000 := by
  refine checkedAt_of_unitPacked (r := cell73719) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_ ?_
  · refine posTest_of_packets (M := 49152) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_ ?_
    · intro k hk
      have hTest : checkedUniformBlocks (fun j => positiveOrdinates cell73719 (256*j) (min 256 (49152-256*j))) 1 192 := by
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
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
      exact checkedUniformBlocks_at (t := fun j => positiveOrdinates cell73719 (256*j) (min 256 (49152-256*j))) hTest (by omega)
    · intro k hk
      have hTest : checkedUniformBlocks (positiveWeights cell73719) 8 24 := by
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
        refine ⟨?_, by decide +kernel⟩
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
    have hTest : checkedUniformBlocks (fun k => edgeVecUnit cell73719 256 (256*(k:ℤ))) 32 24 := by
      refine ⟨?_, cell73719_edge23⟩
      refine ⟨?_, cell73719_edge22⟩
      refine ⟨?_, cell73719_edge21⟩
      refine ⟨?_, cell73719_edge20⟩
      refine ⟨?_, cell73719_edge19⟩
      refine ⟨?_, cell73719_edge18⟩
      refine ⟨?_, cell73719_edge17⟩
      refine ⟨?_, cell73719_edge16⟩
      refine ⟨?_, cell73719_edge15⟩
      refine ⟨?_, cell73719_edge14⟩
      refine ⟨?_, cell73719_edge13⟩
      refine ⟨?_, cell73719_edge12⟩
      refine ⟨?_, cell73719_edge11⟩
      refine ⟨?_, cell73719_edge10⟩
      refine ⟨?_, cell73719_edge09⟩
      refine ⟨?_, cell73719_edge08⟩
      refine ⟨?_, cell73719_edge07⟩
      refine ⟨?_, cell73719_edge06⟩
      refine ⟨?_, cell73719_edge05⟩
      refine ⟨?_, cell73719_edge04⟩
      refine ⟨?_, cell73719_edge03⟩
      refine ⟨?_, cell73719_edge02⟩
      refine ⟨?_, cell73719_edge01⟩
      refine ⟨?_, cell73719_edge00⟩
      trivial
    change k < 768 at hk
    exact checkedUniformBlocks_at (t := (fun k => edgeVecUnit cell73719 256 (256*(k:ℤ)))) hTest (by omega)
  · intro k hk
    have hTest : checkedUniformBlocks (fun k => cellVecChunked cell73719 256 (256*(k:ℤ)) 265930 100000) 32 6 := by
      refine ⟨?_, cell73719_cell05⟩
      refine ⟨?_, cell73719_cell04⟩
      refine ⟨?_, cell73719_cell03⟩
      refine ⟨?_, cell73719_cell02⟩
      refine ⟨?_, cell73719_cell01⟩
      refine ⟨?_, cell73719_cell00⟩
      trivial
    change k < 192 at hk
    exact checkedUniformBlocks_at (t := (fun k => cellVecChunked cell73719 256 (256*(k:ℤ)) 265930 100000)) hTest (by omega)
#print axioms cell73719_checked
end Favard.BalancedEndpointInverse
