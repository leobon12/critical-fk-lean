import CriticalFK.P229Clock
import CriticalFK.S11StatementsClocks

namespace CriticalFK.P229

/-- U6.clockReadout, p. 108, without hypotheses. -/
theorem U6_clockReadout_of : S11.U6_clockReadout := fun _ hz => corner_readout hz

end CriticalFK.P229
