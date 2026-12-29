import CriticalFK.P188Kernel
import CriticalFK.P188Limit

/-! P188: U5.18b, the fresh volume reservoir (pp. 83–84). -/
namespace CriticalFK.P188

/-- U5.18b, pp. 83–84. Only (3.8) is used. -/
theorem U5_18b_of (h1 : CriticalFK.S03.E3_8) : CriticalFK.S09.U5_18b :=
  ⟨ReservoirIdentity_of, ReservoirLocalLimit_of h1, ReservoirSubstitution_of⟩

end CriticalFK.P188
