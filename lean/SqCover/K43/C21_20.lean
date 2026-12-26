import SqWall.Skip
import SqCover.K43.Data
namespace SqCover
set_option maxHeartbeats 0 in
theorem c43_21_20 : ((List.range' 20 2).all fun J' => checkCell T43 (ruleP 20 6213) 200 21 J') = true := by native_decide
end SqCover
