import Favard.DualRowsShard340Positive000
import Favard.DualRowsShard340Positive001
import Favard.DualRowsShard340Vertex000
import Favard.DualRowsShard340Vertex001
import Favard.DualRowsShard340Vertex002
import Favard.DualRowsShard340Vertex003
import Favard.DualRowsShard340Vertex004
import Favard.DualRowsShard340Vertex005
import Favard.DualRowsShard340Edge000
import Favard.DualRowsShard340Edge001
import Favard.DualRowsShard340Cell000
import Favard.DualRowsShard340Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row340Sharded_checked : Checked row340Sharded := by
  refine checked_packed_vertices_split row340Sharded row340Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row340Sharded_positive_0000) row340Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row340Sharded_vertex_0000) row340Sharded_vertex_0016) row340Sharded_vertex_0032) row340Sharded_vertex_0048) row340Sharded_vertex_0064) row340Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row340Sharded_edge_0000) row340Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row340Sharded_cell_0000) row340Sharded_cell_0016)
end Favard.DualRows
