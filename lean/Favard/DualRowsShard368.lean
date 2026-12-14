import Favard.DualRowsShard368Positive000
import Favard.DualRowsShard368Positive001
import Favard.DualRowsShard368Vertex000
import Favard.DualRowsShard368Vertex001
import Favard.DualRowsShard368Vertex002
import Favard.DualRowsShard368Edge000
import Favard.DualRowsShard368Edge001
import Favard.DualRowsShard368Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row368Sharded_checked : Checked row368Sharded := by
  refine checked_packed_vertices_split row368Sharded row368Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row368Sharded_positive_0000) row368Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row368Sharded_vertex_0000) row368Sharded_vertex_0032) row368Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row368Sharded_edge_0000) row368Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row368Sharded_cell_0000)
end Favard.DualRows
