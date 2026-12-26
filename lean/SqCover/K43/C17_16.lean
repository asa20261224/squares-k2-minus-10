import SqWall.Skip
import SqCover.K43.Data
namespace SqCover
set_option maxHeartbeats 0 in
theorem c43_17_16 : ((List.range' 16 2).all fun J' => checkCell T43 (ruleP 20 6213) 200 17 J') = true := by native_decide
end SqCover
