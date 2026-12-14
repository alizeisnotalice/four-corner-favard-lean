import Favard.DualRowsShard3022Positive000
import Favard.DualRowsShard3022Positive001
import Favard.DualRowsShard3022Vertex000
import Favard.DualRowsShard3022Vertex001
import Favard.DualRowsShard3022Vertex002
import Favard.DualRowsShard3022Vertex003
import Favard.DualRowsShard3022Edge000
import Favard.DualRowsShard3022Edge001
import Favard.DualRowsShard3022Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3022Sharded_checked : Checked row3022Sharded := by
  refine checked_packed_vertices_affine_split row3022Sharded row3022Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3022Sharded_positive_0000) row3022Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3022Sharded_vertex_0000) row3022Sharded_vertex_0016) row3022Sharded_vertex_0032) row3022Sharded_vertex_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3022Sharded_edge_0000) row3022Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row3022Sharded_cell_0000)
end Favard.DualRows
