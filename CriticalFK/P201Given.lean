import CriticalFK.P201Inputs
import CriticalFK.P25Exist
import CriticalFK.P25JoFin

/-! The two inputs of `P201.U6_1a_new`, proved by P25. -/
namespace CriticalFK.P201

theorem existsTwoValued : ExistsTwoValued := P25.exists_twoValuedMap
theorem jordanCells : JordanCells := P25.jordan

end CriticalFK.P201
