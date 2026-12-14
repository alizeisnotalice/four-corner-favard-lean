import Favard.DualRowsShard459Positive000
import Favard.DualRowsShard459Positive001
import Favard.DualRowsShard459Positive002
import Favard.DualRowsShard459Positive003
import Favard.DualRowsShard459Positive004
import Favard.DualRowsShard459Positive005
import Favard.DualRowsShard459Vertex000
import Favard.DualRowsShard459Vertex001
import Favard.DualRowsShard459Vertex002
import Favard.DualRowsShard459Vertex003
import Favard.DualRowsShard459Vertex004
import Favard.DualRowsShard459Vertex005
import Favard.DualRowsShard459Vertex006
import Favard.DualRowsShard459Vertex007
import Favard.DualRowsShard459Vertex008
import Favard.DualRowsShard459Vertex009
import Favard.DualRowsShard459Vertex010
import Favard.DualRowsShard459Vertex011
import Favard.DualRowsShard459Edge000
import Favard.DualRowsShard459Edge001
import Favard.DualRowsShard459Edge002
import Favard.DualRowsShard459Edge003
import Favard.DualRowsShard459Edge004
import Favard.DualRowsShard459Edge005
import Favard.DualRowsShard459Cell000
import Favard.DualRowsShard459Cell001
import Favard.DualRowsShard459Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row459Sharded_checked : Checked row459Sharded := by
  refine checked_packed_vertices_split row459Sharded row459Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row459Sharded_positive_0000) row459Sharded_positive_0128) row459Sharded_positive_0256) row459Sharded_positive_0384) row459Sharded_positive_0512) row459Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row459Sharded_vertex_0000) row459Sharded_vertex_0032) row459Sharded_vertex_0064) row459Sharded_vertex_0096) row459Sharded_vertex_0128) row459Sharded_vertex_0160) row459Sharded_vertex_0192) row459Sharded_vertex_0224) row459Sharded_vertex_0256) row459Sharded_vertex_0288) row459Sharded_vertex_0320) row459Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row459Sharded_edge_0000) row459Sharded_edge_0064) row459Sharded_edge_0128) row459Sharded_edge_0192) row459Sharded_edge_0256) row459Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row459Sharded_cell_0000) row459Sharded_cell_0032) row459Sharded_cell_0064)
end Favard.DualRows
