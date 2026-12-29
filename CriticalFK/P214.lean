import CriticalFK.S10StatementsEnergy

namespace CriticalFK.P214

/-- L6.8 uses all three named input clauses, without changing their quantifiers. -/
theorem L6_8_of (h₁ : S10.U6_2e) (h₂ : S10.E6_2) (h₃ : S10.L6_8_mesh) :
    S10.L6_8 := ⟨h₁, h₂, h₃⟩

end CriticalFK.P214

#print axioms CriticalFK.P214.L6_8_of
