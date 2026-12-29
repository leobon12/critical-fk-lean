import CriticalFK.P1201Fibre
import CriticalFK.P1201Int

/-! P1201: the characters at a wall seen from its bounded side. -/
namespace CriticalFK.P1201

/-- **The character at a wall, given the wall and the labelled carpet of its bounded side.** -/
theorem Gap3_of : CriticalFK.P1140.Gap3 :=
  gap3_of_oneWall fun hF t _ hW hp _ h _ hB _ hφ => fibre hF hW hp t h hB hφ

end CriticalFK.P1201

#print axioms CriticalFK.P1201.Gap3_of
