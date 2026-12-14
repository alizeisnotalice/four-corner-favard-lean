import Favard.DualRowsShard3042Positive000
import Favard.DualRowsShard3042Positive001
import Favard.DualRowsShard3042Positive002
import Favard.DualRowsShard3042Vertex000
import Favard.DualRowsShard3042Vertex001
import Favard.DualRowsShard3042Vertex002
import Favard.DualRowsShard3042Vertex003
import Favard.DualRowsShard3042Vertex004
import Favard.DualRowsShard3042Vertex005
import Favard.DualRowsShard3042Vertex006
import Favard.DualRowsShard3042Vertex007
import Favard.DualRowsShard3042Edge000
import Favard.DualRowsShard3042Edge001
import Favard.DualRowsShard3042Edge002
import Favard.DualRowsShard3042Cell000
import Favard.DualRowsShard3042Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3042Sharded_checked : Checked row3042Sharded := by
  refine checked_packed_vertices_affine_split row3042Sharded row3042Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3042Sharded_positive_0000) row3042Sharded_positive_0096) row3042Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3042Sharded_vertex_0000) row3042Sharded_vertex_0016) row3042Sharded_vertex_0032) row3042Sharded_vertex_0048) row3042Sharded_vertex_0064) row3042Sharded_vertex_0080) row3042Sharded_vertex_0096) row3042Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3042Sharded_edge_0000) row3042Sharded_edge_0048) row3042Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3042Sharded_cell_0000) row3042Sharded_cell_0016)
end Favard.DualRows
