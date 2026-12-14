import Favard.DualRowsShard496Positive000
import Favard.DualRowsShard496Positive001
import Favard.DualRowsShard496Positive002
import Favard.DualRowsShard496Positive003
import Favard.DualRowsShard496Positive004
import Favard.DualRowsShard496Positive005
import Favard.DualRowsShard496Vertex000
import Favard.DualRowsShard496Vertex001
import Favard.DualRowsShard496Vertex002
import Favard.DualRowsShard496Vertex003
import Favard.DualRowsShard496Vertex004
import Favard.DualRowsShard496Vertex005
import Favard.DualRowsShard496Vertex006
import Favard.DualRowsShard496Vertex007
import Favard.DualRowsShard496Vertex008
import Favard.DualRowsShard496Vertex009
import Favard.DualRowsShard496Vertex010
import Favard.DualRowsShard496Vertex011
import Favard.DualRowsShard496Edge000
import Favard.DualRowsShard496Edge001
import Favard.DualRowsShard496Edge002
import Favard.DualRowsShard496Edge003
import Favard.DualRowsShard496Edge004
import Favard.DualRowsShard496Edge005
import Favard.DualRowsShard496Cell000
import Favard.DualRowsShard496Cell001
import Favard.DualRowsShard496Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row496Sharded_checked : Checked row496Sharded := by
  refine checked_packed_vertices_split row496Sharded row496Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row496Sharded_positive_0000) row496Sharded_positive_0128) row496Sharded_positive_0256) row496Sharded_positive_0384) row496Sharded_positive_0512) row496Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row496Sharded_vertex_0000) row496Sharded_vertex_0032) row496Sharded_vertex_0064) row496Sharded_vertex_0096) row496Sharded_vertex_0128) row496Sharded_vertex_0160) row496Sharded_vertex_0192) row496Sharded_vertex_0224) row496Sharded_vertex_0256) row496Sharded_vertex_0288) row496Sharded_vertex_0320) row496Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row496Sharded_edge_0000) row496Sharded_edge_0064) row496Sharded_edge_0128) row496Sharded_edge_0192) row496Sharded_edge_0256) row496Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row496Sharded_cell_0000) row496Sharded_cell_0032) row496Sharded_cell_0064)
end Favard.DualRows
