import Favard.DualRowsShard262Positive000
import Favard.DualRowsShard262Vertex000
import Favard.DualRowsShard262Edge000
import Favard.DualRowsShard262Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row262Sharded_checked : Checked row262Sharded := by
  refine checked_packed_vertices_split row262Sharded row262Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row262Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row262Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row262Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row262Sharded_cell_0000)
end Favard.DualRows
