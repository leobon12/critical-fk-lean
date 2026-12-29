import CriticalFK.P970Excursions
import CriticalFK.P970Turns

/-! Positive births have equal side flags on a common oriented clock prefix. -/
namespace CriticalFK.P970

theorem Gap1_of : CriticalFK.P929.Gap1 :=
  Gap1_of_steps excursionsMatch_of tourTurns_of

end CriticalFK.P970
