import CriticalFK.P1050Step
import CriticalFK.P1050Weights

/-! One localized square-contraction step, with no additional hypotheses. -/

namespace CriticalFK.P1050

theorem Gap2_of : CriticalFK.P890.Gap2 :=
  Gap2_outline cellEstimate_of weightEstimate_of detectEstimate_of

end CriticalFK.P1050

#print axioms CriticalFK.P1050.Gap2_of
