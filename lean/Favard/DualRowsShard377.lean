import Favard.DualRowsShard377Positive000
import Favard.DualRowsShard377Positive001
import Favard.DualRowsShard377Vertex000
import Favard.DualRowsShard377Vertex001
import Favard.DualRowsShard377Vertex002
import Favard.DualRowsShard377Edge000
import Favard.DualRowsShard377Edge001
import Favard.DualRowsShard377Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row377Sharded_checked : Checked row377Sharded := by
  refine checked_packed_vertices_split row377Sharded row377Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row377Sharded_positive_0000) row377Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row377Sharded_vertex_0000) row377Sharded_vertex_0032) row377Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row377Sharded_edge_0000) row377Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row377Sharded_cell_0000)
end Favard.DualRows
