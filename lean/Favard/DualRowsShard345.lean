import Favard.DualRowsShard345Positive000
import Favard.DualRowsShard345Positive001
import Favard.DualRowsShard345Vertex000
import Favard.DualRowsShard345Vertex001
import Favard.DualRowsShard345Vertex002
import Favard.DualRowsShard345Vertex003
import Favard.DualRowsShard345Vertex004
import Favard.DualRowsShard345Vertex005
import Favard.DualRowsShard345Edge000
import Favard.DualRowsShard345Edge001
import Favard.DualRowsShard345Cell000
import Favard.DualRowsShard345Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row345Sharded_checked : Checked row345Sharded := by
  refine checked_packed_vertices_split row345Sharded row345Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row345Sharded_positive_0000) row345Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row345Sharded_vertex_0000) row345Sharded_vertex_0016) row345Sharded_vertex_0032) row345Sharded_vertex_0048) row345Sharded_vertex_0064) row345Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row345Sharded_edge_0000) row345Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row345Sharded_cell_0000) row345Sharded_cell_0016)
end Favard.DualRows
