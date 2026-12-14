import Favard.DualRowsShard461Positive000
import Favard.DualRowsShard461Positive001
import Favard.DualRowsShard461Positive002
import Favard.DualRowsShard461Positive003
import Favard.DualRowsShard461Positive004
import Favard.DualRowsShard461Positive005
import Favard.DualRowsShard461Vertex000
import Favard.DualRowsShard461Vertex001
import Favard.DualRowsShard461Vertex002
import Favard.DualRowsShard461Vertex003
import Favard.DualRowsShard461Vertex004
import Favard.DualRowsShard461Vertex005
import Favard.DualRowsShard461Vertex006
import Favard.DualRowsShard461Vertex007
import Favard.DualRowsShard461Vertex008
import Favard.DualRowsShard461Vertex009
import Favard.DualRowsShard461Vertex010
import Favard.DualRowsShard461Vertex011
import Favard.DualRowsShard461Edge000
import Favard.DualRowsShard461Edge001
import Favard.DualRowsShard461Edge002
import Favard.DualRowsShard461Edge003
import Favard.DualRowsShard461Edge004
import Favard.DualRowsShard461Edge005
import Favard.DualRowsShard461Cell000
import Favard.DualRowsShard461Cell001
import Favard.DualRowsShard461Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row461Sharded_checked : Checked row461Sharded := by
  refine checked_packed_vertices_split row461Sharded row461Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row461Sharded_positive_0000) row461Sharded_positive_0128) row461Sharded_positive_0256) row461Sharded_positive_0384) row461Sharded_positive_0512) row461Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row461Sharded_vertex_0000) row461Sharded_vertex_0032) row461Sharded_vertex_0064) row461Sharded_vertex_0096) row461Sharded_vertex_0128) row461Sharded_vertex_0160) row461Sharded_vertex_0192) row461Sharded_vertex_0224) row461Sharded_vertex_0256) row461Sharded_vertex_0288) row461Sharded_vertex_0320) row461Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row461Sharded_edge_0000) row461Sharded_edge_0064) row461Sharded_edge_0128) row461Sharded_edge_0192) row461Sharded_edge_0256) row461Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row461Sharded_cell_0000) row461Sharded_cell_0032) row461Sharded_cell_0064)
end Favard.DualRows
