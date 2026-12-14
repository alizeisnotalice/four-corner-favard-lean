import Favard.DualRowsShard353Positive000
import Favard.DualRowsShard353Positive001
import Favard.DualRowsShard353Vertex000
import Favard.DualRowsShard353Vertex001
import Favard.DualRowsShard353Vertex002
import Favard.DualRowsShard353Edge000
import Favard.DualRowsShard353Edge001
import Favard.DualRowsShard353Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row353Sharded_checked : Checked row353Sharded := by
  refine checked_packed_vertices_split row353Sharded row353Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row353Sharded_positive_0000) row353Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row353Sharded_vertex_0000) row353Sharded_vertex_0032) row353Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row353Sharded_edge_0000) row353Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row353Sharded_cell_0000)
end Favard.DualRows
