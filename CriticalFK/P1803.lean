import CriticalFK.P1629Compiler
import CriticalFK.P1803Side
import CriticalFK.P1803Birth

/-! P1803: the length ledger, piece 7 of the plan P1629. -/
namespace CriticalFK.P1803

/-- **The length ledger.** -/
theorem Gap7_of : CriticalFK.P1629.Gap7 := fun _ hN hs =>
  ⟨perimeter_of hN, fun a _ h => source_of a h, before_of hs, after_of hs⟩

end CriticalFK.P1803
#print axioms CriticalFK.P1803.Gap7_of
