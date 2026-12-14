import Favard.DualRowsShard361Positive000
import Favard.DualRowsShard361Positive001
import Favard.DualRowsShard361Vertex000
import Favard.DualRowsShard361Vertex001
import Favard.DualRowsShard361Vertex002
import Favard.DualRowsShard361Edge000
import Favard.DualRowsShard361Edge001
import Favard.DualRowsShard361Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row361Sharded_checked : Checked row361Sharded := by
  refine checked_packed_vertices_split row361Sharded row361Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row361Sharded_positive_0000) row361Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row361Sharded_vertex_0000) row361Sharded_vertex_0032) row361Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row361Sharded_edge_0000) row361Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row361Sharded_cell_0000)
end Favard.DualRows
