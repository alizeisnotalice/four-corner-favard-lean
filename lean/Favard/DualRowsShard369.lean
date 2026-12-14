import Favard.DualRowsShard369Positive000
import Favard.DualRowsShard369Positive001
import Favard.DualRowsShard369Vertex000
import Favard.DualRowsShard369Vertex001
import Favard.DualRowsShard369Vertex002
import Favard.DualRowsShard369Edge000
import Favard.DualRowsShard369Edge001
import Favard.DualRowsShard369Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row369Sharded_checked : Checked row369Sharded := by
  refine checked_packed_vertices_split row369Sharded row369Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row369Sharded_positive_0000) row369Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row369Sharded_vertex_0000) row369Sharded_vertex_0032) row369Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row369Sharded_edge_0000) row369Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row369Sharded_cell_0000)
end Favard.DualRows
