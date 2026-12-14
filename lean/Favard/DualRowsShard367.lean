import Favard.DualRowsShard367Positive000
import Favard.DualRowsShard367Positive001
import Favard.DualRowsShard367Vertex000
import Favard.DualRowsShard367Vertex001
import Favard.DualRowsShard367Vertex002
import Favard.DualRowsShard367Edge000
import Favard.DualRowsShard367Edge001
import Favard.DualRowsShard367Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row367Sharded_checked : Checked row367Sharded := by
  refine checked_packed_vertices_split row367Sharded row367Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row367Sharded_positive_0000) row367Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row367Sharded_vertex_0000) row367Sharded_vertex_0032) row367Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row367Sharded_edge_0000) row367Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row367Sharded_cell_0000)
end Favard.DualRows
