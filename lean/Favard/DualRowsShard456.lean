import Favard.DualRowsShard456Positive000
import Favard.DualRowsShard456Positive001
import Favard.DualRowsShard456Positive002
import Favard.DualRowsShard456Positive003
import Favard.DualRowsShard456Positive004
import Favard.DualRowsShard456Positive005
import Favard.DualRowsShard456Vertex000
import Favard.DualRowsShard456Vertex001
import Favard.DualRowsShard456Vertex002
import Favard.DualRowsShard456Vertex003
import Favard.DualRowsShard456Vertex004
import Favard.DualRowsShard456Vertex005
import Favard.DualRowsShard456Vertex006
import Favard.DualRowsShard456Vertex007
import Favard.DualRowsShard456Vertex008
import Favard.DualRowsShard456Vertex009
import Favard.DualRowsShard456Vertex010
import Favard.DualRowsShard456Vertex011
import Favard.DualRowsShard456Edge000
import Favard.DualRowsShard456Edge001
import Favard.DualRowsShard456Edge002
import Favard.DualRowsShard456Edge003
import Favard.DualRowsShard456Edge004
import Favard.DualRowsShard456Edge005
import Favard.DualRowsShard456Cell000
import Favard.DualRowsShard456Cell001
import Favard.DualRowsShard456Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row456Sharded_checked : Checked row456Sharded := by
  refine checked_packed_vertices_split row456Sharded row456Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row456Sharded_positive_0000) row456Sharded_positive_0128) row456Sharded_positive_0256) row456Sharded_positive_0384) row456Sharded_positive_0512) row456Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row456Sharded_vertex_0000) row456Sharded_vertex_0032) row456Sharded_vertex_0064) row456Sharded_vertex_0096) row456Sharded_vertex_0128) row456Sharded_vertex_0160) row456Sharded_vertex_0192) row456Sharded_vertex_0224) row456Sharded_vertex_0256) row456Sharded_vertex_0288) row456Sharded_vertex_0320) row456Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row456Sharded_edge_0000) row456Sharded_edge_0064) row456Sharded_edge_0128) row456Sharded_edge_0192) row456Sharded_edge_0256) row456Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row456Sharded_cell_0000) row456Sharded_cell_0032) row456Sharded_cell_0064)
end Favard.DualRows
