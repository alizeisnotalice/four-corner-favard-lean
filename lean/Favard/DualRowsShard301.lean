import Favard.DualRowsShard301Positive000
import Favard.DualRowsShard301Vertex000
import Favard.DualRowsShard301Edge000
import Favard.DualRowsShard301Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row301Sharded_checked : Checked row301Sharded := by
  refine checked_packed_vertices_split row301Sharded row301Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row301Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row301Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row301Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row301Sharded_cell_0000)
end Favard.DualRows
