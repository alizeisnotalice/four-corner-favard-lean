import Favard.DualRowsShard374Positive000
import Favard.DualRowsShard374Positive001
import Favard.DualRowsShard374Vertex000
import Favard.DualRowsShard374Vertex001
import Favard.DualRowsShard374Vertex002
import Favard.DualRowsShard374Edge000
import Favard.DualRowsShard374Edge001
import Favard.DualRowsShard374Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row374Sharded_checked : Checked row374Sharded := by
  refine checked_packed_vertices_split row374Sharded row374Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row374Sharded_positive_0000) row374Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row374Sharded_vertex_0000) row374Sharded_vertex_0032) row374Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row374Sharded_edge_0000) row374Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row374Sharded_cell_0000)
end Favard.DualRows
