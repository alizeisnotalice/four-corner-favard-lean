import Favard.BalancedUpperBlocks.Row72Chunk00
import Favard.BalancedUpperBlocks.Row72Chunk08
import Favard.BalancedUpperBlocks.Row72Chunk16
import Favard.BalancedUpperBlocks.Row72Chunk24
import Favard.BalancedUpperBlocks.Row72Chunk32
import Favard.BalancedUpperBlocks.Row72Chunk40
import Favard.BalancedUpperBlocks.Row72Chunk48
import Favard.BalancedUpperBlocks.Row72Chunk56
import Favard.BalancedUpperBlocks.Row72Chunk64
import Favard.BalancedUpperBlocks.Row72Chunk72
import Favard.BalancedUpperBlocks.Row72Chunk80
import Favard.BalancedUpperBlocks.Row72Chunk88
import Favard.BalancedUpperBlocks.Row72Chunk96

/-! The complete fixed wall certificate for index -72. -/
namespace Favard.BalancedRows

theorem upper72_checked : wallCheck row72 :=
  wallCheck_of_window _ (window_join row72_chunk0 (window_join row72_chunk8 (window_join row72_chunk16 (window_join row72_chunk24 (window_join row72_chunk32 (window_join row72_chunk40 (window_join row72_chunk48 (window_join row72_chunk56 (window_join row72_chunk64 (window_join row72_chunk72 (window_join row72_chunk80 (window_join row72_chunk88 (row72_chunk96)))))))))))))

#print axioms upper72_checked

end Favard.BalancedRows
