import Favard.DualRowsShard3027Positive000
import Favard.DualRowsShard3027Positive001
import Favard.DualRowsShard3027Vertex000
import Favard.DualRowsShard3027Vertex001
import Favard.DualRowsShard3027Vertex002
import Favard.DualRowsShard3027Vertex003
import Favard.DualRowsShard3027Vertex004
import Favard.DualRowsShard3027Edge000
import Favard.DualRowsShard3027Edge001
import Favard.DualRowsShard3027Cell000
import Favard.DualRowsShard3027Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3027Sharded_checked : Checked row3027Sharded := by
  refine checked_packed_vertices_affine_split row3027Sharded row3027Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3027Sharded_positive_0000) row3027Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3027Sharded_vertex_0000) row3027Sharded_vertex_0016) row3027Sharded_vertex_0032) row3027Sharded_vertex_0048) row3027Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3027Sharded_edge_0000) row3027Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3027Sharded_cell_0000) row3027Sharded_cell_0016)
end Favard.DualRows
