import Favard.DualRowsShard373Positive000
import Favard.DualRowsShard373Positive001
import Favard.DualRowsShard373Vertex000
import Favard.DualRowsShard373Vertex001
import Favard.DualRowsShard373Vertex002
import Favard.DualRowsShard373Edge000
import Favard.DualRowsShard373Edge001
import Favard.DualRowsShard373Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row373Sharded_checked : Checked row373Sharded := by
  refine checked_packed_vertices_split row373Sharded row373Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row373Sharded_positive_0000) row373Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row373Sharded_vertex_0000) row373Sharded_vertex_0032) row373Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row373Sharded_edge_0000) row373Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row373Sharded_cell_0000)
end Favard.DualRows
