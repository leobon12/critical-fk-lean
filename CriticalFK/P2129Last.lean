import CriticalFK.P2129
import CriticalFK.P2051Plan

open CriticalFK.P2129 in
theorem CriticalFK.P2129.Gap3_of : CriticalFK.P2051.Gap3 :=
  fun _ => ⟨fun n => 8 * many n + 2, fun _ hF _ => ⟨facts_of hF, ⟨(held_of hF).apart, (held_of hF).seen, (held_of hF).openSlot, (held_of hF).rim⟩⟩⟩
#print axioms CriticalFK.P2129.Gap3_of
