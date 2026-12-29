import CriticalFK.S09StatementsCounting
import CriticalFK.P180Measure

/-! P192: assembling count stability and the exact inverse counting identity. -/
namespace CriticalFK.P192

theorem U5_19a_from (h : CriticalFK.S09.QualifyingCountConvergence) :
    CriticalFK.S09.U5_19a :=
  ⟨h, CriticalFK.P180.InverseCounting_of⟩

end CriticalFK.P192
