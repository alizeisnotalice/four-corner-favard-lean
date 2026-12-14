import Favard.DualRowsShard497Positive000
import Favard.DualRowsShard497Positive001
import Favard.DualRowsShard497Positive002
import Favard.DualRowsShard497Positive003
import Favard.DualRowsShard497Positive004
import Favard.DualRowsShard497Positive005
import Favard.DualRowsShard497Vertex000
import Favard.DualRowsShard497Vertex001
import Favard.DualRowsShard497Vertex002
import Favard.DualRowsShard497Vertex003
import Favard.DualRowsShard497Vertex004
import Favard.DualRowsShard497Vertex005
import Favard.DualRowsShard497Vertex006
import Favard.DualRowsShard497Vertex007
import Favard.DualRowsShard497Vertex008
import Favard.DualRowsShard497Vertex009
import Favard.DualRowsShard497Vertex010
import Favard.DualRowsShard497Vertex011
import Favard.DualRowsShard497Edge000
import Favard.DualRowsShard497Edge001
import Favard.DualRowsShard497Edge002
import Favard.DualRowsShard497Edge003
import Favard.DualRowsShard497Edge004
import Favard.DualRowsShard497Edge005
import Favard.DualRowsShard497Cell000
import Favard.DualRowsShard497Cell001
import Favard.DualRowsShard497Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row497Sharded_checked : Checked row497Sharded := by
  refine checked_packed_vertices_split row497Sharded row497Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row497Sharded_positive_0000) row497Sharded_positive_0128) row497Sharded_positive_0256) row497Sharded_positive_0384) row497Sharded_positive_0512) row497Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row497Sharded_vertex_0000) row497Sharded_vertex_0032) row497Sharded_vertex_0064) row497Sharded_vertex_0096) row497Sharded_vertex_0128) row497Sharded_vertex_0160) row497Sharded_vertex_0192) row497Sharded_vertex_0224) row497Sharded_vertex_0256) row497Sharded_vertex_0288) row497Sharded_vertex_0320) row497Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row497Sharded_edge_0000) row497Sharded_edge_0064) row497Sharded_edge_0128) row497Sharded_edge_0192) row497Sharded_edge_0256) row497Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row497Sharded_cell_0000) row497Sharded_cell_0032) row497Sharded_cell_0064)
end Favard.DualRows
