import CriticalFK.P164Swallow
import CriticalFK.P164Fork

/-! Hand-in of P164: `U5_11_ladder_of` (in `P164Ladder.lean`, no hypothesis) and
`P5_11a_of` (from L5.1 alone). -/
namespace CriticalFK.P164

/-- P5.11a, p. 74: strict swallowing of interior labels, and fork transmission. -/
theorem P5_11a_of (h : CriticalFK.S07.L5_1) : CriticalFK.S08.P5_11a :=
  ⟨fixed_label h, random_labels h, strictForkTransmission⟩

example : CriticalFK.S08.U5_11_ladder := U5_11_ladder_of

#print axioms P5_11a_of
#print axioms U5_11_ladder_of

end CriticalFK.P164
