import Favard.DualRowsShard421Positive000
import Favard.DualRowsShard421Positive001
import Favard.DualRowsShard421Positive002
import Favard.DualRowsShard421Positive003
import Favard.DualRowsShard421Vertex000
import Favard.DualRowsShard421Vertex001
import Favard.DualRowsShard421Vertex002
import Favard.DualRowsShard421Vertex003
import Favard.DualRowsShard421Vertex004
import Favard.DualRowsShard421Vertex005
import Favard.DualRowsShard421Edge000
import Favard.DualRowsShard421Edge001
import Favard.DualRowsShard421Edge002
import Favard.DualRowsShard421Edge003
import Favard.DualRowsShard421Cell000
import Favard.DualRowsShard421Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row421Sharded_checked : Checked row421Sharded := by
  refine checked_packed_vertices_affine_split row421Sharded row421Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row421Sharded_positive_0000) row421Sharded_positive_0096) row421Sharded_positive_0192) row421Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row421Sharded_vertex_0000) row421Sharded_vertex_0032) row421Sharded_vertex_0064) row421Sharded_vertex_0096) row421Sharded_vertex_0128) row421Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row421Sharded_edge_0000) row421Sharded_edge_0048) row421Sharded_edge_0096) row421Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (by trivial) row421Sharded_cell_0000) row421Sharded_cell_0032)
end Favard.DualRows
