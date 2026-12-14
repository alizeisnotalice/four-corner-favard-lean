import Favard.BalancedUpperBlocks.Row144Chunk00
import Favard.BalancedUpperBlocks.Row144Chunk08
import Favard.BalancedUpperBlocks.Row144Chunk16
import Favard.BalancedUpperBlocks.Row144Chunk24
import Favard.BalancedUpperBlocks.Row144Chunk32
import Favard.BalancedUpperBlocks.Row144Chunk40
import Favard.BalancedUpperBlocks.Row144Chunk48
import Favard.BalancedUpperBlocks.Row144Chunk56
import Favard.BalancedUpperBlocks.Row144Chunk64
import Favard.BalancedUpperBlocks.Row144Chunk72
import Favard.BalancedUpperBlocks.Row144Chunk80
import Favard.BalancedUpperBlocks.Row144Chunk88
import Favard.BalancedUpperBlocks.Row144Chunk96

/-! The complete fixed wall certificate for index -144. -/
namespace Favard.BalancedRows

theorem upper144_checked : wallCheck row144 :=
  wallCheck_of_window _ (window_join row144_chunk0 (window_join row144_chunk8 (window_join row144_chunk16 (window_join row144_chunk24 (window_join row144_chunk32 (window_join row144_chunk40 (window_join row144_chunk48 (window_join row144_chunk56 (window_join row144_chunk64 (window_join row144_chunk72 (window_join row144_chunk80 (window_join row144_chunk88 (row144_chunk96)))))))))))))

#print axioms upper144_checked

end Favard.BalancedRows
