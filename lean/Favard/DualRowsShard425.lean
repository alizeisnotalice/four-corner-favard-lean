import Favard.DualRowsShard425Positive000
import Favard.DualRowsShard425Positive001
import Favard.DualRowsShard425Positive002
import Favard.DualRowsShard425Positive003
import Favard.DualRowsShard425Vertex000
import Favard.DualRowsShard425Vertex001
import Favard.DualRowsShard425Vertex002
import Favard.DualRowsShard425Vertex003
import Favard.DualRowsShard425Vertex004
import Favard.DualRowsShard425Vertex005
import Favard.DualRowsShard425Edge000
import Favard.DualRowsShard425Edge001
import Favard.DualRowsShard425Edge002
import Favard.DualRowsShard425Edge003
import Favard.DualRowsShard425Cell000
import Favard.DualRowsShard425Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row425Sharded_checked : Checked row425Sharded := by
  refine checked_packed_vertices_affine_split row425Sharded row425Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row425Sharded_positive_0000) row425Sharded_positive_0096) row425Sharded_positive_0192) row425Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row425Sharded_vertex_0000) row425Sharded_vertex_0032) row425Sharded_vertex_0064) row425Sharded_vertex_0096) row425Sharded_vertex_0128) row425Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row425Sharded_edge_0000) row425Sharded_edge_0048) row425Sharded_edge_0096) row425Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (by trivial) row425Sharded_cell_0000) row425Sharded_cell_0032)
end Favard.DualRows
