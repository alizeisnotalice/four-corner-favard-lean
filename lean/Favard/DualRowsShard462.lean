import Favard.DualRowsShard462Positive000
import Favard.DualRowsShard462Positive001
import Favard.DualRowsShard462Positive002
import Favard.DualRowsShard462Positive003
import Favard.DualRowsShard462Positive004
import Favard.DualRowsShard462Positive005
import Favard.DualRowsShard462Vertex000
import Favard.DualRowsShard462Vertex001
import Favard.DualRowsShard462Vertex002
import Favard.DualRowsShard462Vertex003
import Favard.DualRowsShard462Vertex004
import Favard.DualRowsShard462Vertex005
import Favard.DualRowsShard462Vertex006
import Favard.DualRowsShard462Vertex007
import Favard.DualRowsShard462Vertex008
import Favard.DualRowsShard462Vertex009
import Favard.DualRowsShard462Vertex010
import Favard.DualRowsShard462Vertex011
import Favard.DualRowsShard462Edge000
import Favard.DualRowsShard462Edge001
import Favard.DualRowsShard462Edge002
import Favard.DualRowsShard462Edge003
import Favard.DualRowsShard462Edge004
import Favard.DualRowsShard462Edge005
import Favard.DualRowsShard462Cell000
import Favard.DualRowsShard462Cell001
import Favard.DualRowsShard462Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row462Sharded_checked : Checked row462Sharded := by
  refine checked_packed_vertices_split row462Sharded row462Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row462Sharded_positive_0000) row462Sharded_positive_0128) row462Sharded_positive_0256) row462Sharded_positive_0384) row462Sharded_positive_0512) row462Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row462Sharded_vertex_0000) row462Sharded_vertex_0032) row462Sharded_vertex_0064) row462Sharded_vertex_0096) row462Sharded_vertex_0128) row462Sharded_vertex_0160) row462Sharded_vertex_0192) row462Sharded_vertex_0224) row462Sharded_vertex_0256) row462Sharded_vertex_0288) row462Sharded_vertex_0320) row462Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row462Sharded_edge_0000) row462Sharded_edge_0064) row462Sharded_edge_0128) row462Sharded_edge_0192) row462Sharded_edge_0256) row462Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row462Sharded_cell_0000) row462Sharded_cell_0032) row462Sharded_cell_0064)
end Favard.DualRows
