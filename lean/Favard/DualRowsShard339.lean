import Favard.DualRowsShard339Positive000
import Favard.DualRowsShard339Positive001
import Favard.DualRowsShard339Vertex000
import Favard.DualRowsShard339Vertex001
import Favard.DualRowsShard339Vertex002
import Favard.DualRowsShard339Vertex003
import Favard.DualRowsShard339Vertex004
import Favard.DualRowsShard339Vertex005
import Favard.DualRowsShard339Edge000
import Favard.DualRowsShard339Edge001
import Favard.DualRowsShard339Cell000
import Favard.DualRowsShard339Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row339Sharded_checked : Checked row339Sharded := by
  refine checked_packed_vertices_split row339Sharded row339Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row339Sharded_positive_0000) row339Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row339Sharded_vertex_0000) row339Sharded_vertex_0016) row339Sharded_vertex_0032) row339Sharded_vertex_0048) row339Sharded_vertex_0064) row339Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row339Sharded_edge_0000) row339Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row339Sharded_cell_0000) row339Sharded_cell_0016)
end Favard.DualRows
