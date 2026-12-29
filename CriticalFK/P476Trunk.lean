import CriticalFK.P476Line
import CriticalFK.S44StatementsSource

/-! The directed-line identity with the named mixed-source input of task M. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P476

/-- The completed trunk in its length clock is the directed level line. -/
theorem Line_trunk_of
    (H : CriticalFK.S44.CritMap_exists)
    (HT : CriticalFK.S44.Q13_transport)
    (HL : CriticalFK.S44.Line_trace)
    (HC : CriticalFK.S44.Q17_clock)
    (HQ : CriticalFK.S44.Q16_curve)
    (hS : CriticalFK.S44.Q16_source) : CriticalFK.S44.Line_trunk :=
  line_trunk_of_source H HT HL HC HQ hS

end CriticalFK.P476
