import Favard.BalancedUpperWindows

set_option Elab.async false

namespace Favard.BalancedRows

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem row120_chunk32 : Window row120 32 8 :=
  window_of_check _ _ _ (by decide)

end Favard.BalancedRows
