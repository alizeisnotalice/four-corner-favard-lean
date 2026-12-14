import Favard.DualRowsShard362Positive000
import Favard.DualRowsShard362Positive001
import Favard.DualRowsShard362Vertex000
import Favard.DualRowsShard362Vertex001
import Favard.DualRowsShard362Vertex002
import Favard.DualRowsShard362Edge000
import Favard.DualRowsShard362Edge001
import Favard.DualRowsShard362Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row362Sharded_checked : Checked row362Sharded := by
  refine checked_packed_vertices_split row362Sharded row362Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row362Sharded_positive_0000) row362Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row362Sharded_vertex_0000) row362Sharded_vertex_0032) row362Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row362Sharded_edge_0000) row362Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row362Sharded_cell_0000)
end Favard.DualRows
