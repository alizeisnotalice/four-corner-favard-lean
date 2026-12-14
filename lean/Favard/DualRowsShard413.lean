import Favard.DualRowsShard413Positive000
import Favard.DualRowsShard413Positive001
import Favard.DualRowsShard413Positive002
import Favard.DualRowsShard413Positive003
import Favard.DualRowsShard413Positive004
import Favard.DualRowsShard413Positive005
import Favard.DualRowsShard413Positive006
import Favard.DualRowsShard413Positive007
import Favard.DualRowsShard413Positive008
import Favard.DualRowsShard413Positive009
import Favard.DualRowsShard413Positive010
import Favard.DualRowsShard413Positive011
import Favard.DualRowsShard413Vertex000
import Favard.DualRowsShard413Vertex001
import Favard.DualRowsShard413Vertex002
import Favard.DualRowsShard413Vertex003
import Favard.DualRowsShard413Vertex004
import Favard.DualRowsShard413Vertex005
import Favard.DualRowsShard413Edge000
import Favard.DualRowsShard413Edge001
import Favard.DualRowsShard413Edge002
import Favard.DualRowsShard413Edge003
import Favard.DualRowsShard413Edge004
import Favard.DualRowsShard413Edge005
import Favard.DualRowsShard413Cell000
import Favard.DualRowsShard413Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row413Sharded_checked : Checked row413Sharded := by
  refine checked_packed_vertices row413Sharded row413Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row413Sharded_positive_0000) row413Sharded_positive_0032) row413Sharded_positive_0064) row413Sharded_positive_0096) row413Sharded_positive_0128) row413Sharded_positive_0160) row413Sharded_positive_0192) row413Sharded_positive_0224) row413Sharded_positive_0256) row413Sharded_positive_0288) row413Sharded_positive_0320) row413Sharded_positive_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row413Sharded_vertex_0000) row413Sharded_vertex_0032) row413Sharded_vertex_0064) row413Sharded_vertex_0096) row413Sharded_vertex_0128) row413Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row413Sharded_edge_0000) row413Sharded_edge_0032) row413Sharded_edge_0064) row413Sharded_edge_0096) row413Sharded_edge_0128) row413Sharded_edge_0160)
  · exact (joinPacketShard (joinPacketShard (by trivial) row413Sharded_cell_0000) row413Sharded_cell_0032)
end Favard.DualRows
