import CriticalFK.P366Lower
import CriticalFK.P366Covers

/-! P366, assembly. `U9_lower_chain_of`, `L9_2_lower_of` and
`U9_small_circuits_of` have no hypotheses; `L9_2_upper_of` uses only U9.upper-chain. -/
namespace CriticalFK.P366

/-- L9.2 lower part, without hypotheses. -/
theorem L9_2_lower_of : CriticalFK.S17.L9_2_lower := L9_2_lower_from U9_lower_chain_of

end CriticalFK.P366
