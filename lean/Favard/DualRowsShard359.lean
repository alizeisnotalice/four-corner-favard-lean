import Favard.DualRowsShard359Positive000
import Favard.DualRowsShard359Positive001
import Favard.DualRowsShard359Vertex000
import Favard.DualRowsShard359Vertex001
import Favard.DualRowsShard359Vertex002
import Favard.DualRowsShard359Edge000
import Favard.DualRowsShard359Edge001
import Favard.DualRowsShard359Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row359Sharded_checked : Checked row359Sharded := by
  refine checked_packed_vertices_split row359Sharded row359Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row359Sharded_positive_0000) row359Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row359Sharded_vertex_0000) row359Sharded_vertex_0032) row359Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row359Sharded_edge_0000) row359Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row359Sharded_cell_0000)
end Favard.DualRows
