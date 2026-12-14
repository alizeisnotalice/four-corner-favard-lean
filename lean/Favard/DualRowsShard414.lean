import Favard.DualRowsShard414Positive000
import Favard.DualRowsShard414Positive001
import Favard.DualRowsShard414Positive002
import Favard.DualRowsShard414Positive003
import Favard.DualRowsShard414Positive004
import Favard.DualRowsShard414Positive005
import Favard.DualRowsShard414Positive006
import Favard.DualRowsShard414Positive007
import Favard.DualRowsShard414Positive008
import Favard.DualRowsShard414Positive009
import Favard.DualRowsShard414Positive010
import Favard.DualRowsShard414Positive011
import Favard.DualRowsShard414Vertex000
import Favard.DualRowsShard414Vertex001
import Favard.DualRowsShard414Vertex002
import Favard.DualRowsShard414Vertex003
import Favard.DualRowsShard414Vertex004
import Favard.DualRowsShard414Vertex005
import Favard.DualRowsShard414Edge000
import Favard.DualRowsShard414Edge001
import Favard.DualRowsShard414Edge002
import Favard.DualRowsShard414Edge003
import Favard.DualRowsShard414Edge004
import Favard.DualRowsShard414Edge005
import Favard.DualRowsShard414Cell000
import Favard.DualRowsShard414Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row414Sharded_checked : Checked row414Sharded := by
  refine checked_packed_vertices row414Sharded row414Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row414Sharded_positive_0000) row414Sharded_positive_0032) row414Sharded_positive_0064) row414Sharded_positive_0096) row414Sharded_positive_0128) row414Sharded_positive_0160) row414Sharded_positive_0192) row414Sharded_positive_0224) row414Sharded_positive_0256) row414Sharded_positive_0288) row414Sharded_positive_0320) row414Sharded_positive_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row414Sharded_vertex_0000) row414Sharded_vertex_0032) row414Sharded_vertex_0064) row414Sharded_vertex_0096) row414Sharded_vertex_0128) row414Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row414Sharded_edge_0000) row414Sharded_edge_0032) row414Sharded_edge_0064) row414Sharded_edge_0096) row414Sharded_edge_0128) row414Sharded_edge_0160)
  · exact (joinPacketShard (joinPacketShard (by trivial) row414Sharded_cell_0000) row414Sharded_cell_0032)
end Favard.DualRows
