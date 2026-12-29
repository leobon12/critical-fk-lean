import CriticalFK.S08StatementsPeeling
import CriticalFK.P160StepMass
import CriticalFK.P160Chain
import CriticalFK.P160Explore

/-! L5.10b, from the recursion E3.3 alone. -/
namespace CriticalFK.P160

theorem L5_10b_of (hr : CriticalFK.S03.E3_3) : CriticalFK.S08.L5_10b :=
  ⟨assembly_law, orientations_of, fun b => peelingSequenceLaw_spec (peelStep_le_one hr) b,
    fun b n F _ G _ => exploration_law b n F G⟩

end CriticalFK.P160
