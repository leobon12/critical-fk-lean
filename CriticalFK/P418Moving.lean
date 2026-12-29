import CriticalFK.P418Repaired
import CriticalFK.S22StatementsGraphs

/-! P418: U11.7b and E11.22 for the total finite observation of S22. -/
namespace CriticalFK.P418

theorem finiteJoint_eq (n : ℕ+) (a : NNReal) :
    S22.finiteJointMeasure n a = finiteLaw n a := rfl

theorem U11_7b_of : S22.U11_7b := Repaired.U11_7b_proved

theorem E11_22_of : S22.E11_22 := Repaired.E11_22_proved

end CriticalFK.P418
