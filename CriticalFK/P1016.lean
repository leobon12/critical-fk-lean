import CriticalFK.P1016Geometry

/-! P1016: opposite-parity contact geometry, in both orders and in the
retained real lift. No preceding statement is assumed. -/
namespace CriticalFK.P1016

theorem Gap14_of : CriticalFK.P801.Gap14 :=
  Gap14_from crossingBound contactBound

#print axioms Gap14_of

end CriticalFK.P1016
