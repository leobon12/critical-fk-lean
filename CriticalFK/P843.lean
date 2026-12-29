import CriticalFK.P843Entries
import CriticalFK.P843Birth
import CriticalFK.P843Children

/-! P843: deterministic replay from matching eligible streams and birth seeds. -/
namespace CriticalFK.P843

theorem Gap6_of : CriticalFK.P657.Gap6 :=
  Gap6_plan Gap1_of Gap2_of Gap3_of

end CriticalFK.P843

#print axioms CriticalFK.P843.Gap6_of
