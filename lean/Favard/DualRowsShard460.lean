import Favard.DualRowsShard460Positive000
import Favard.DualRowsShard460Positive001
import Favard.DualRowsShard460Positive002
import Favard.DualRowsShard460Positive003
import Favard.DualRowsShard460Positive004
import Favard.DualRowsShard460Positive005
import Favard.DualRowsShard460Vertex000
import Favard.DualRowsShard460Vertex001
import Favard.DualRowsShard460Vertex002
import Favard.DualRowsShard460Vertex003
import Favard.DualRowsShard460Vertex004
import Favard.DualRowsShard460Vertex005
import Favard.DualRowsShard460Vertex006
import Favard.DualRowsShard460Vertex007
import Favard.DualRowsShard460Vertex008
import Favard.DualRowsShard460Vertex009
import Favard.DualRowsShard460Vertex010
import Favard.DualRowsShard460Vertex011
import Favard.DualRowsShard460Edge000
import Favard.DualRowsShard460Edge001
import Favard.DualRowsShard460Edge002
import Favard.DualRowsShard460Edge003
import Favard.DualRowsShard460Edge004
import Favard.DualRowsShard460Edge005
import Favard.DualRowsShard460Cell000
import Favard.DualRowsShard460Cell001
import Favard.DualRowsShard460Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row460Sharded_checked : Checked row460Sharded := by
  refine checked_packed_vertices_split row460Sharded row460Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row460Sharded_positive_0000) row460Sharded_positive_0128) row460Sharded_positive_0256) row460Sharded_positive_0384) row460Sharded_positive_0512) row460Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row460Sharded_vertex_0000) row460Sharded_vertex_0032) row460Sharded_vertex_0064) row460Sharded_vertex_0096) row460Sharded_vertex_0128) row460Sharded_vertex_0160) row460Sharded_vertex_0192) row460Sharded_vertex_0224) row460Sharded_vertex_0256) row460Sharded_vertex_0288) row460Sharded_vertex_0320) row460Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row460Sharded_edge_0000) row460Sharded_edge_0064) row460Sharded_edge_0128) row460Sharded_edge_0192) row460Sharded_edge_0256) row460Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row460Sharded_cell_0000) row460Sharded_cell_0032) row460Sharded_cell_0064)
end Favard.DualRows
