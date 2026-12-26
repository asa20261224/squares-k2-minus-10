import SqWall.Skip
import SqCover.K43.Data
namespace SqCover
set_option maxHeartbeats 0 in
theorem c43_20_10 : ((List.range' 10 2).all fun J' => checkCell T43 (ruleP 20 6213) 200 20 J') = true := by native_decide
end SqCover
