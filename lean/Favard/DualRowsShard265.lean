import Favard.DualRowsShard265Positive000
import Favard.DualRowsShard265Vertex000
import Favard.DualRowsShard265Edge000
import Favard.DualRowsShard265Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row265Sharded_checked : Checked row265Sharded := by
  refine checked_packed_vertices_split row265Sharded row265Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row265Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row265Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row265Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row265Sharded_cell_0000)
end Favard.DualRows
