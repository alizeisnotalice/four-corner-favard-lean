import Favard.DualRowsShard422Positive000
import Favard.DualRowsShard422Positive001
import Favard.DualRowsShard422Positive002
import Favard.DualRowsShard422Positive003
import Favard.DualRowsShard422Vertex000
import Favard.DualRowsShard422Vertex001
import Favard.DualRowsShard422Vertex002
import Favard.DualRowsShard422Vertex003
import Favard.DualRowsShard422Vertex004
import Favard.DualRowsShard422Vertex005
import Favard.DualRowsShard422Edge000
import Favard.DualRowsShard422Edge001
import Favard.DualRowsShard422Edge002
import Favard.DualRowsShard422Edge003
import Favard.DualRowsShard422Cell000
import Favard.DualRowsShard422Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row422Sharded_checked : Checked row422Sharded := by
  refine checked_packed_vertices_affine_split row422Sharded row422Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row422Sharded_positive_0000) row422Sharded_positive_0096) row422Sharded_positive_0192) row422Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row422Sharded_vertex_0000) row422Sharded_vertex_0032) row422Sharded_vertex_0064) row422Sharded_vertex_0096) row422Sharded_vertex_0128) row422Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row422Sharded_edge_0000) row422Sharded_edge_0048) row422Sharded_edge_0096) row422Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (by trivial) row422Sharded_cell_0000) row422Sharded_cell_0032)
end Favard.DualRows
