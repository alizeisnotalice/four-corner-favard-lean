import Favard.DualRowsShard297Positive000
import Favard.DualRowsShard297Vertex000
import Favard.DualRowsShard297Edge000
import Favard.DualRowsShard297Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row297Sharded_checked : Checked row297Sharded := by
  refine checked_packed_vertices_split row297Sharded row297Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row297Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row297Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row297Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row297Sharded_cell_0000)
end Favard.DualRows
