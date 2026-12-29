import CriticalFK.S07RepairP156
import CriticalFK.S07StatementsMain
import CriticalFK.S07StatementsContinuations
import CriticalFK.S10StatementsCapture
import CriticalFK.S44StatementsTexts
import CriticalFK.S44StatementsLine

/-! K22: the texts of Section 5 have two names (`S07`, `S10` and, since the exchange of the definitions, `S44`). They are the same propositions by definition. -/
namespace CriticalFK.K22

theorem countable_same (h : S44.CountableConstruction) : S07.CountableConstruction := h
theorem readout_same (h : S44.CriticalReadout_measurable) : S07.CriticalReadout_measurable := h
theorem P5_3_same (h : S44.P5_3) : S07.P5_3 := h
theorem P5_3_mixed_same (h : S44.P5_3_mixed) : S07.P5_3_mixed := h
theorem P5_7_same (h : S44.P5_7) : S07.P5_7 := h
theorem P5_7a_same (h : S44.P5_7a) : S07.P5_7a := h
theorem P5_7b_same (h : S44.P5_7b) : S07.P5_7b := h
theorem P5_7_line_same (h : S44.P5_7_line) : S10.P5_7_line := h

end CriticalFK.K22
