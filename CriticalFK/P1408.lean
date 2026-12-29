import CriticalFK.P1408Tests

namespace CriticalFK.P1408

/-- Countably many protected tests detect failure of the improved upper bound.
The quantitative ordinary input supplies the finite-optimum circuit regularity;
L9.4 supplies endpoint continuity on the same full-measure sample event. -/
theorem Gap1_of (hi : CriticalFK.I01.OrdinaryShortcutInput)
    (h4 : CriticalFK.S17.L9_4) : CriticalFK.P522.Gap1 :=
  Gap1_outline hi h4 detection_of

end CriticalFK.P1408
