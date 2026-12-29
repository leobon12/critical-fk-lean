import CriticalFK.P604Plan
import CriticalFK.P848Up
import CriticalFK.P848Low

/-! P848: `P604.Gap5`, the tails of the area of `below`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace CriticalFK.P848
open P604

theorem Gap5_of : CriticalFK.P604.Gap5 := fun hP hU hL _ =>
  ⟨weight_tendsto hP, fun _ hl => ⟨upper hP hU hl, lower hP hL hl⟩⟩

end CriticalFK.P848
