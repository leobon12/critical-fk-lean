import CriticalFK.P435Cut
import CriticalFK.P435C2
import CriticalFK.P435Reflect
import CriticalFK.P435Masses
import CriticalFK.P434Match
import CriticalFK.P281ChainMain
import CriticalFK.P281Disk
import CriticalFK.P291Totals

/-! P435: the four statements with the proved inputs put in. What is left open: `Q7_R`, `Q8_Z`, `Q8_bound`. -/

set_option autoImplicit false

namespace CriticalFK.P435

theorem Q9_reflect_proved : CriticalFK.S41.Q9_reflect := Q9_reflect_of (P281.Q3_reflect_chain_of P149.local_chaos)

theorem C2_of_first (h : CriticalFK.S41.Q9_first) : CriticalFK.S41.C2 := C2_of h Q9_reflect_proved (P434.Q9_match_of h Q9_reflect_proved)

theorem C2_masses_of_C2 (h : CriticalFK.S41.C2) : CriticalFK.S41.C2_masses :=
  C2_masses_of h P280.Q3_lengths_of P280.Q3_density_of (P281.Q3_disk_of P149.local_chaos) P434.q3_chain P291.Cut_totals_of

theorem C2_of_inputs (h7 : CriticalFK.S41.Q7_R) (hZ : CriticalFK.S41.Q8_Z) (h8 : CriticalFK.S41.Q8_bound) : CriticalFK.S41.C2 :=
  C2_of_first (Q9_first_of h7 hZ h8)

theorem C2_masses_of_inputs (h7 : CriticalFK.S41.Q7_R) (hZ : CriticalFK.S41.Q8_Z) (h8 : CriticalFK.S41.Q8_bound) : CriticalFK.S41.C2_masses :=
  C2_masses_of_C2 (C2_of_inputs h7 hZ h8)

end CriticalFK.P435
