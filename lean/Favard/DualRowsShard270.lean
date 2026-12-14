import Favard.DualRowsShard270Positive000
import Favard.DualRowsShard270Vertex000
import Favard.DualRowsShard270Edge000
import Favard.DualRowsShard270Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row270Sharded_checked : Checked row270Sharded := by
  refine checked_packed_vertices_split row270Sharded row270Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row270Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row270Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row270Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row270Sharded_cell_0000)
end Favard.DualRows
