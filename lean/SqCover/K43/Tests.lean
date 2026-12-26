import SqWall.PerCheck
import SqCover.K43.Data
/-! The tests of the table for `K = 43`. -/
namespace SqCover
theorem tab43 : tabOK T43 = true := by native_decide
theorem lin43 : linOK T43 = true := by native_decide
theorem per43 : perOK T43 20 = true := by native_decide
theorem mid43 : midOK T43 20 = true := by native_decide
theorem tot43 : totOK T43 20 10 = true := by native_decide
theorem near43 : ∀ j < 20, rowOK T43 2700 j = true := by native_decide
end SqCover
