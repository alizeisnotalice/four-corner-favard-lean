import Favard.DualRowsShard360Positive000
import Favard.DualRowsShard360Positive001
import Favard.DualRowsShard360Vertex000
import Favard.DualRowsShard360Vertex001
import Favard.DualRowsShard360Vertex002
import Favard.DualRowsShard360Edge000
import Favard.DualRowsShard360Edge001
import Favard.DualRowsShard360Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row360Sharded_checked : Checked row360Sharded := by
  refine checked_packed_vertices_split row360Sharded row360Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row360Sharded_positive_0000) row360Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row360Sharded_vertex_0000) row360Sharded_vertex_0032) row360Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row360Sharded_edge_0000) row360Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row360Sharded_cell_0000)
end Favard.DualRows
