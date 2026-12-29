import CriticalFK.P542Gaps
import CriticalFK.P548Plan

/-! `P542.Gap3` (the mosaics of the maps with exactly n edges settle) is a case of two pieces of the plan of P548. -/
namespace CriticalFK.P542

theorem Gap3_of_shared (h1 : CriticalFK.P548.Gap1) (h2 : CriticalFK.P548.Gap2) : CriticalFK.P542.Gap3 :=
  fun n Ω _ x hx => CriticalFK.P548.surfacesSettle_of h1 h2 (.unit n) Ω x hx

end CriticalFK.P542
