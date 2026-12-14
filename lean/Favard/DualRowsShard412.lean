import Favard.DualRowsShard412Positive000
import Favard.DualRowsShard412Positive001
import Favard.DualRowsShard412Positive002
import Favard.DualRowsShard412Positive003
import Favard.DualRowsShard412Positive004
import Favard.DualRowsShard412Positive005
import Favard.DualRowsShard412Positive006
import Favard.DualRowsShard412Positive007
import Favard.DualRowsShard412Positive008
import Favard.DualRowsShard412Positive009
import Favard.DualRowsShard412Positive010
import Favard.DualRowsShard412Positive011
import Favard.DualRowsShard412Vertex000
import Favard.DualRowsShard412Vertex001
import Favard.DualRowsShard412Vertex002
import Favard.DualRowsShard412Vertex003
import Favard.DualRowsShard412Vertex004
import Favard.DualRowsShard412Vertex005
import Favard.DualRowsShard412Edge000
import Favard.DualRowsShard412Edge001
import Favard.DualRowsShard412Edge002
import Favard.DualRowsShard412Edge003
import Favard.DualRowsShard412Edge004
import Favard.DualRowsShard412Edge005
import Favard.DualRowsShard412Cell000
import Favard.DualRowsShard412Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row412Sharded_checked : Checked row412Sharded := by
  refine checked_packed_vertices row412Sharded row412Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row412Sharded_positive_0000) row412Sharded_positive_0032) row412Sharded_positive_0064) row412Sharded_positive_0096) row412Sharded_positive_0128) row412Sharded_positive_0160) row412Sharded_positive_0192) row412Sharded_positive_0224) row412Sharded_positive_0256) row412Sharded_positive_0288) row412Sharded_positive_0320) row412Sharded_positive_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row412Sharded_vertex_0000) row412Sharded_vertex_0032) row412Sharded_vertex_0064) row412Sharded_vertex_0096) row412Sharded_vertex_0128) row412Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row412Sharded_edge_0000) row412Sharded_edge_0032) row412Sharded_edge_0064) row412Sharded_edge_0096) row412Sharded_edge_0128) row412Sharded_edge_0160)
  · exact (joinPacketShard (joinPacketShard (by trivial) row412Sharded_cell_0000) row412Sharded_cell_0032)
end Favard.DualRows
