import Favard.DualRowsShard303Positive000
import Favard.DualRowsShard303Vertex000
import Favard.DualRowsShard303Edge000
import Favard.DualRowsShard303Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row303Sharded_checked : Checked row303Sharded := by
  refine checked_packed_vertices_split row303Sharded row303Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row303Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row303Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row303Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row303Sharded_cell_0000)
end Favard.DualRows
