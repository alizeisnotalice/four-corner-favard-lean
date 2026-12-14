import Favard.DualRowsShard291Positive000
import Favard.DualRowsShard291Vertex000
import Favard.DualRowsShard291Edge000
import Favard.DualRowsShard291Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row291Sharded_checked : Checked row291Sharded := by
  refine checked_packed_vertices_split row291Sharded row291Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row291Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row291Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row291Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row291Sharded_cell_0000)
end Favard.DualRows
