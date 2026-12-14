import Favard.DualRowsShard370Positive000
import Favard.DualRowsShard370Positive001
import Favard.DualRowsShard370Vertex000
import Favard.DualRowsShard370Vertex001
import Favard.DualRowsShard370Vertex002
import Favard.DualRowsShard370Edge000
import Favard.DualRowsShard370Edge001
import Favard.DualRowsShard370Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row370Sharded_checked : Checked row370Sharded := by
  refine checked_packed_vertices_split row370Sharded row370Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row370Sharded_positive_0000) row370Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row370Sharded_vertex_0000) row370Sharded_vertex_0032) row370Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row370Sharded_edge_0000) row370Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row370Sharded_cell_0000)
end Favard.DualRows
