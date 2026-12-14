import Favard.DualRowsShard323Positive000
import Favard.DualRowsShard323Vertex000
import Favard.DualRowsShard323Edge000
import Favard.DualRowsShard323Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row323Sharded_checked : Checked row323Sharded := by
  refine checked_packed_vertices_split row323Sharded row323Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row323Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row323Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row323Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row323Sharded_cell_0000)
end Favard.DualRows
