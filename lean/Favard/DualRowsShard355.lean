import Favard.DualRowsShard355Positive000
import Favard.DualRowsShard355Positive001
import Favard.DualRowsShard355Vertex000
import Favard.DualRowsShard355Vertex001
import Favard.DualRowsShard355Vertex002
import Favard.DualRowsShard355Edge000
import Favard.DualRowsShard355Edge001
import Favard.DualRowsShard355Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row355Sharded_checked : Checked row355Sharded := by
  refine checked_packed_vertices_split row355Sharded row355Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row355Sharded_positive_0000) row355Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row355Sharded_vertex_0000) row355Sharded_vertex_0032) row355Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row355Sharded_edge_0000) row355Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row355Sharded_cell_0000)
end Favard.DualRows
