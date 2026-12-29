import CriticalFK.P215Approximation

namespace CriticalFK.P215

/-- Assemble precisely the three named clauses of L6.9. -/
theorem L6_9_of (h1 : CriticalFK.S10.L6_9_balls)
    (h2 : CriticalFK.S10.L6_9_local)
    (h3 : CriticalFK.S10.L6_9_approximation) : CriticalFK.S10.L6_9 :=
  ⟨h1, h2, h3⟩

/-- The completed construction, discharging all three L6.9 clauses. -/
theorem L6_9_of_geometry (h1 : CriticalFK.S10.U6_1a)
    (h2 : CriticalFK.S10.P6_1) (h3 : CriticalFK.S10.L6_8) : CriticalFK.S10.L6_9 :=
  L6_9_of (L6_9_balls_of h1 h2 h3) (L6_9_local_of h2)
    (L6_9_approximation_of h1 h2 h3)

end CriticalFK.P215
