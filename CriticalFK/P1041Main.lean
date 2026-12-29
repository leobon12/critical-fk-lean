import CriticalFK.P1041Meas
import CriticalFK.P1041Seen

/-! P1041: `P990.Gap3`. -/
set_option autoImplicit false

namespace CriticalFK.P1041

/-- **Borel countable assembly of transported loops.** -/
theorem Gap3_of : P990.Gap3 := fun h =>
  ⟨asm, asm_meas h, fun _ _ _ _ _ hf _ hF => asm_seen hf hF⟩

#print axioms Gap3_of

end CriticalFK.P1041
