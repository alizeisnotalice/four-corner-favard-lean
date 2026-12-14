import Favard.DualRowsShard357Positive000
import Favard.DualRowsShard357Positive001
import Favard.DualRowsShard357Vertex000
import Favard.DualRowsShard357Vertex001
import Favard.DualRowsShard357Vertex002
import Favard.DualRowsShard357Edge000
import Favard.DualRowsShard357Edge001
import Favard.DualRowsShard357Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row357Sharded_checked : Checked row357Sharded := by
  refine checked_packed_vertices_split row357Sharded row357Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row357Sharded_positive_0000) row357Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row357Sharded_vertex_0000) row357Sharded_vertex_0032) row357Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row357Sharded_edge_0000) row357Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row357Sharded_cell_0000)
end Favard.DualRows
