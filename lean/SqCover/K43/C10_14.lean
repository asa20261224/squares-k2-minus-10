import SqWall.Skip
import SqCover.K43.Data
namespace SqCover
set_option maxHeartbeats 0 in
theorem c43_10_14 : ((List.range' 14 2).all fun J' => checkCell T43 (ruleP 20 6213) 200 10 J') = true := by native_decide
end SqCover
