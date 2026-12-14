import Favard.BalancedUpperBlocks.Row120Chunk00
import Favard.BalancedUpperBlocks.Row120Chunk08
import Favard.BalancedUpperBlocks.Row120Chunk16
import Favard.BalancedUpperBlocks.Row120Chunk24
import Favard.BalancedUpperBlocks.Row120Chunk32
import Favard.BalancedUpperBlocks.Row120Chunk40
import Favard.BalancedUpperBlocks.Row120Chunk48
import Favard.BalancedUpperBlocks.Row120Chunk56
import Favard.BalancedUpperBlocks.Row120Chunk64
import Favard.BalancedUpperBlocks.Row120Chunk72
import Favard.BalancedUpperBlocks.Row120Chunk80
import Favard.BalancedUpperBlocks.Row120Chunk88
import Favard.BalancedUpperBlocks.Row120Chunk96

/-! The complete fixed wall certificate for index -120. -/
namespace Favard.BalancedRows

theorem upper120_checked : wallCheck row120 :=
  wallCheck_of_window _ (window_join row120_chunk0 (window_join row120_chunk8 (window_join row120_chunk16 (window_join row120_chunk24 (window_join row120_chunk32 (window_join row120_chunk40 (window_join row120_chunk48 (window_join row120_chunk56 (window_join row120_chunk64 (window_join row120_chunk72 (window_join row120_chunk80 (window_join row120_chunk88 (row120_chunk96)))))))))))))

#print axioms upper120_checked

end Favard.BalancedRows
