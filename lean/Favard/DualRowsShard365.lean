import Favard.DualRowsShard365Positive000
import Favard.DualRowsShard365Positive001
import Favard.DualRowsShard365Vertex000
import Favard.DualRowsShard365Vertex001
import Favard.DualRowsShard365Vertex002
import Favard.DualRowsShard365Edge000
import Favard.DualRowsShard365Edge001
import Favard.DualRowsShard365Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row365Sharded_checked : Checked row365Sharded := by
  refine checked_packed_vertices_split row365Sharded row365Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row365Sharded_positive_0000) row365Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row365Sharded_vertex_0000) row365Sharded_vertex_0032) row365Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row365Sharded_edge_0000) row365Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row365Sharded_cell_0000)
end Favard.DualRows
