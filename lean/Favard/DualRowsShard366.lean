import Favard.DualRowsShard366Positive000
import Favard.DualRowsShard366Positive001
import Favard.DualRowsShard366Vertex000
import Favard.DualRowsShard366Vertex001
import Favard.DualRowsShard366Vertex002
import Favard.DualRowsShard366Edge000
import Favard.DualRowsShard366Edge001
import Favard.DualRowsShard366Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row366Sharded_checked : Checked row366Sharded := by
  refine checked_packed_vertices_split row366Sharded row366Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row366Sharded_positive_0000) row366Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row366Sharded_vertex_0000) row366Sharded_vertex_0032) row366Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row366Sharded_edge_0000) row366Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row366Sharded_cell_0000)
end Favard.DualRows
