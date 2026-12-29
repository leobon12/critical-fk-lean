import CriticalFK.P560Plan
import CriticalFK.P1578
import CriticalFK.P1579

/-! `P560.Gap1` is the pair of the two finite facts proved for the plan P1163. -/
theorem CriticalFK.P560.Gap1_of_shared : CriticalFK.P560.Gap1 :=
  ⟨CriticalFK.P1578.Gap1_of, CriticalFK.P1579.Gap2_of⟩
#print axioms CriticalFK.P560.Gap1_of_shared
