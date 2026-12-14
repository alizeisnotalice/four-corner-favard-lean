import Favard.DualRowsShard411Positive000
import Favard.DualRowsShard411Positive001
import Favard.DualRowsShard411Positive002
import Favard.DualRowsShard411Positive003
import Favard.DualRowsShard411Positive004
import Favard.DualRowsShard411Positive005
import Favard.DualRowsShard411Positive006
import Favard.DualRowsShard411Positive007
import Favard.DualRowsShard411Positive008
import Favard.DualRowsShard411Positive009
import Favard.DualRowsShard411Positive010
import Favard.DualRowsShard411Positive011
import Favard.DualRowsShard411Vertex000
import Favard.DualRowsShard411Vertex001
import Favard.DualRowsShard411Vertex002
import Favard.DualRowsShard411Vertex003
import Favard.DualRowsShard411Vertex004
import Favard.DualRowsShard411Vertex005
import Favard.DualRowsShard411Edge000
import Favard.DualRowsShard411Edge001
import Favard.DualRowsShard411Edge002
import Favard.DualRowsShard411Edge003
import Favard.DualRowsShard411Edge004
import Favard.DualRowsShard411Edge005
import Favard.DualRowsShard411Cell000
import Favard.DualRowsShard411Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row411Sharded_checked : Checked row411Sharded := by
  refine checked_packed_vertices row411Sharded row411Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row411Sharded_positive_0000) row411Sharded_positive_0032) row411Sharded_positive_0064) row411Sharded_positive_0096) row411Sharded_positive_0128) row411Sharded_positive_0160) row411Sharded_positive_0192) row411Sharded_positive_0224) row411Sharded_positive_0256) row411Sharded_positive_0288) row411Sharded_positive_0320) row411Sharded_positive_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row411Sharded_vertex_0000) row411Sharded_vertex_0032) row411Sharded_vertex_0064) row411Sharded_vertex_0096) row411Sharded_vertex_0128) row411Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row411Sharded_edge_0000) row411Sharded_edge_0032) row411Sharded_edge_0064) row411Sharded_edge_0096) row411Sharded_edge_0128) row411Sharded_edge_0160)
  · exact (joinPacketShard (joinPacketShard (by trivial) row411Sharded_cell_0000) row411Sharded_cell_0032)
end Favard.DualRows
