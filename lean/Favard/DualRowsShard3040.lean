import Favard.DualRowsShard3040Positive000
import Favard.DualRowsShard3040Positive001
import Favard.DualRowsShard3040Positive002
import Favard.DualRowsShard3040Vertex000
import Favard.DualRowsShard3040Vertex001
import Favard.DualRowsShard3040Vertex002
import Favard.DualRowsShard3040Vertex003
import Favard.DualRowsShard3040Vertex004
import Favard.DualRowsShard3040Vertex005
import Favard.DualRowsShard3040Vertex006
import Favard.DualRowsShard3040Edge000
import Favard.DualRowsShard3040Edge001
import Favard.DualRowsShard3040Edge002
import Favard.DualRowsShard3040Cell000
import Favard.DualRowsShard3040Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3040Sharded_checked : Checked row3040Sharded := by
  refine checked_packed_vertices_affine_split row3040Sharded row3040Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3040Sharded_positive_0000) row3040Sharded_positive_0096) row3040Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3040Sharded_vertex_0000) row3040Sharded_vertex_0016) row3040Sharded_vertex_0032) row3040Sharded_vertex_0048) row3040Sharded_vertex_0064) row3040Sharded_vertex_0080) row3040Sharded_vertex_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3040Sharded_edge_0000) row3040Sharded_edge_0048) row3040Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3040Sharded_cell_0000) row3040Sharded_cell_0016)
end Favard.DualRows
