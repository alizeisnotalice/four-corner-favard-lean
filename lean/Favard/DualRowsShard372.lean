import Favard.DualRowsShard372Positive000
import Favard.DualRowsShard372Positive001
import Favard.DualRowsShard372Vertex000
import Favard.DualRowsShard372Vertex001
import Favard.DualRowsShard372Vertex002
import Favard.DualRowsShard372Edge000
import Favard.DualRowsShard372Edge001
import Favard.DualRowsShard372Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row372Sharded_checked : Checked row372Sharded := by
  refine checked_packed_vertices_split row372Sharded row372Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row372Sharded_positive_0000) row372Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row372Sharded_vertex_0000) row372Sharded_vertex_0032) row372Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row372Sharded_edge_0000) row372Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row372Sharded_cell_0000)
end Favard.DualRows
