import Favard.DualRowsShard399Positive000
import Favard.DualRowsShard399Positive001
import Favard.DualRowsShard399Vertex000
import Favard.DualRowsShard399Vertex001
import Favard.DualRowsShard399Vertex002
import Favard.DualRowsShard399Vertex003
import Favard.DualRowsShard399Vertex004
import Favard.DualRowsShard399Vertex005
import Favard.DualRowsShard399Edge000
import Favard.DualRowsShard399Edge001
import Favard.DualRowsShard399Cell000
import Favard.DualRowsShard399Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row399Sharded_checked : Checked row399Sharded := by
  refine checked_packed_vertices_affine_split row399Sharded row399Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row399Sharded_positive_0000) row399Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row399Sharded_vertex_0000) row399Sharded_vertex_0016) row399Sharded_vertex_0032) row399Sharded_vertex_0048) row399Sharded_vertex_0064) row399Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row399Sharded_edge_0000) row399Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row399Sharded_cell_0000) row399Sharded_cell_0016)
end Favard.DualRows
