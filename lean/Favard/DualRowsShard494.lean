import Favard.DualRowsShard494Positive000
import Favard.DualRowsShard494Positive001
import Favard.DualRowsShard494Positive002
import Favard.DualRowsShard494Positive003
import Favard.DualRowsShard494Positive004
import Favard.DualRowsShard494Positive005
import Favard.DualRowsShard494Vertex000
import Favard.DualRowsShard494Vertex001
import Favard.DualRowsShard494Vertex002
import Favard.DualRowsShard494Vertex003
import Favard.DualRowsShard494Vertex004
import Favard.DualRowsShard494Vertex005
import Favard.DualRowsShard494Vertex006
import Favard.DualRowsShard494Vertex007
import Favard.DualRowsShard494Vertex008
import Favard.DualRowsShard494Vertex009
import Favard.DualRowsShard494Vertex010
import Favard.DualRowsShard494Vertex011
import Favard.DualRowsShard494Edge000
import Favard.DualRowsShard494Edge001
import Favard.DualRowsShard494Edge002
import Favard.DualRowsShard494Edge003
import Favard.DualRowsShard494Edge004
import Favard.DualRowsShard494Edge005
import Favard.DualRowsShard494Cell000
import Favard.DualRowsShard494Cell001
import Favard.DualRowsShard494Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row494Sharded_checked : Checked row494Sharded := by
  refine checked_packed_vertices_split row494Sharded row494Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row494Sharded_positive_0000) row494Sharded_positive_0128) row494Sharded_positive_0256) row494Sharded_positive_0384) row494Sharded_positive_0512) row494Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row494Sharded_vertex_0000) row494Sharded_vertex_0032) row494Sharded_vertex_0064) row494Sharded_vertex_0096) row494Sharded_vertex_0128) row494Sharded_vertex_0160) row494Sharded_vertex_0192) row494Sharded_vertex_0224) row494Sharded_vertex_0256) row494Sharded_vertex_0288) row494Sharded_vertex_0320) row494Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row494Sharded_edge_0000) row494Sharded_edge_0064) row494Sharded_edge_0128) row494Sharded_edge_0192) row494Sharded_edge_0256) row494Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row494Sharded_cell_0000) row494Sharded_cell_0032) row494Sharded_cell_0064)
end Favard.DualRows
