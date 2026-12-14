import Favard.DualRowsShard423Positive000
import Favard.DualRowsShard423Positive001
import Favard.DualRowsShard423Positive002
import Favard.DualRowsShard423Positive003
import Favard.DualRowsShard423Vertex000
import Favard.DualRowsShard423Vertex001
import Favard.DualRowsShard423Vertex002
import Favard.DualRowsShard423Vertex003
import Favard.DualRowsShard423Vertex004
import Favard.DualRowsShard423Vertex005
import Favard.DualRowsShard423Edge000
import Favard.DualRowsShard423Edge001
import Favard.DualRowsShard423Edge002
import Favard.DualRowsShard423Edge003
import Favard.DualRowsShard423Cell000
import Favard.DualRowsShard423Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row423Sharded_checked : Checked row423Sharded := by
  refine checked_packed_vertices_affine_split row423Sharded row423Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row423Sharded_positive_0000) row423Sharded_positive_0096) row423Sharded_positive_0192) row423Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row423Sharded_vertex_0000) row423Sharded_vertex_0032) row423Sharded_vertex_0064) row423Sharded_vertex_0096) row423Sharded_vertex_0128) row423Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row423Sharded_edge_0000) row423Sharded_edge_0048) row423Sharded_edge_0096) row423Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (by trivial) row423Sharded_cell_0000) row423Sharded_cell_0032)
end Favard.DualRows
