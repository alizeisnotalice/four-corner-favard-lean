import Favard.DualRowsShard455Positive000
import Favard.DualRowsShard455Positive001
import Favard.DualRowsShard455Positive002
import Favard.DualRowsShard455Positive003
import Favard.DualRowsShard455Positive004
import Favard.DualRowsShard455Positive005
import Favard.DualRowsShard455Vertex000
import Favard.DualRowsShard455Vertex001
import Favard.DualRowsShard455Vertex002
import Favard.DualRowsShard455Vertex003
import Favard.DualRowsShard455Vertex004
import Favard.DualRowsShard455Vertex005
import Favard.DualRowsShard455Vertex006
import Favard.DualRowsShard455Vertex007
import Favard.DualRowsShard455Vertex008
import Favard.DualRowsShard455Vertex009
import Favard.DualRowsShard455Vertex010
import Favard.DualRowsShard455Vertex011
import Favard.DualRowsShard455Edge000
import Favard.DualRowsShard455Edge001
import Favard.DualRowsShard455Edge002
import Favard.DualRowsShard455Edge003
import Favard.DualRowsShard455Edge004
import Favard.DualRowsShard455Edge005
import Favard.DualRowsShard455Cell000
import Favard.DualRowsShard455Cell001
import Favard.DualRowsShard455Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row455Sharded_checked : Checked row455Sharded := by
  refine checked_packed_vertices_split row455Sharded row455Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row455Sharded_positive_0000) row455Sharded_positive_0128) row455Sharded_positive_0256) row455Sharded_positive_0384) row455Sharded_positive_0512) row455Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row455Sharded_vertex_0000) row455Sharded_vertex_0032) row455Sharded_vertex_0064) row455Sharded_vertex_0096) row455Sharded_vertex_0128) row455Sharded_vertex_0160) row455Sharded_vertex_0192) row455Sharded_vertex_0224) row455Sharded_vertex_0256) row455Sharded_vertex_0288) row455Sharded_vertex_0320) row455Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row455Sharded_edge_0000) row455Sharded_edge_0064) row455Sharded_edge_0128) row455Sharded_edge_0192) row455Sharded_edge_0256) row455Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row455Sharded_cell_0000) row455Sharded_cell_0032) row455Sharded_cell_0064)
end Favard.DualRows
