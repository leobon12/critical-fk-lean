import CriticalFK.P1334
import CriticalFK.P1682Closed

/-! `P881.Gap1`: no integer relation with a macroscopic part. From the plan P1682, whose pieces are all proved. -/
theorem CriticalFK.P1334.Gap1_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) : CriticalFK.P881.Gap1 :=
  CriticalFK.P1334.Gap1_of_affine (CriticalFK.P1682.Gap1_of h1 h2)
#print axioms CriticalFK.P1334.Gap1_of
