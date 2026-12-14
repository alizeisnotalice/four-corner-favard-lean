import Favard.DualRowsShard352Positive000
import Favard.DualRowsShard352Positive001
import Favard.DualRowsShard352Vertex000
import Favard.DualRowsShard352Vertex001
import Favard.DualRowsShard352Vertex002
import Favard.DualRowsShard352Edge000
import Favard.DualRowsShard352Edge001
import Favard.DualRowsShard352Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row352Sharded_checked : Checked row352Sharded := by
  refine checked_packed_vertices_split row352Sharded row352Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row352Sharded_positive_0000) row352Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row352Sharded_vertex_0000) row352Sharded_vertex_0032) row352Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row352Sharded_edge_0000) row352Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row352Sharded_cell_0000)
end Favard.DualRows
