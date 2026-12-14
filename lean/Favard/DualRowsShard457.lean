import Favard.DualRowsShard457Positive000
import Favard.DualRowsShard457Positive001
import Favard.DualRowsShard457Positive002
import Favard.DualRowsShard457Positive003
import Favard.DualRowsShard457Positive004
import Favard.DualRowsShard457Positive005
import Favard.DualRowsShard457Vertex000
import Favard.DualRowsShard457Vertex001
import Favard.DualRowsShard457Vertex002
import Favard.DualRowsShard457Vertex003
import Favard.DualRowsShard457Vertex004
import Favard.DualRowsShard457Vertex005
import Favard.DualRowsShard457Vertex006
import Favard.DualRowsShard457Vertex007
import Favard.DualRowsShard457Vertex008
import Favard.DualRowsShard457Vertex009
import Favard.DualRowsShard457Vertex010
import Favard.DualRowsShard457Vertex011
import Favard.DualRowsShard457Edge000
import Favard.DualRowsShard457Edge001
import Favard.DualRowsShard457Edge002
import Favard.DualRowsShard457Edge003
import Favard.DualRowsShard457Edge004
import Favard.DualRowsShard457Edge005
import Favard.DualRowsShard457Cell000
import Favard.DualRowsShard457Cell001
import Favard.DualRowsShard457Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row457Sharded_checked : Checked row457Sharded := by
  refine checked_packed_vertices_split row457Sharded row457Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row457Sharded_positive_0000) row457Sharded_positive_0128) row457Sharded_positive_0256) row457Sharded_positive_0384) row457Sharded_positive_0512) row457Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row457Sharded_vertex_0000) row457Sharded_vertex_0032) row457Sharded_vertex_0064) row457Sharded_vertex_0096) row457Sharded_vertex_0128) row457Sharded_vertex_0160) row457Sharded_vertex_0192) row457Sharded_vertex_0224) row457Sharded_vertex_0256) row457Sharded_vertex_0288) row457Sharded_vertex_0320) row457Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row457Sharded_edge_0000) row457Sharded_edge_0064) row457Sharded_edge_0128) row457Sharded_edge_0192) row457Sharded_edge_0256) row457Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row457Sharded_cell_0000) row457Sharded_cell_0032) row457Sharded_cell_0064)
end Favard.DualRows
