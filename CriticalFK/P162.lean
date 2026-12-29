import CriticalFK.P162Assembly
import CriticalFK.P161
import CriticalFK.P75SpectralIdentification
import CriticalFK.P76ResolventFromRecursion
import CriticalFK.P76Hilbert
import CriticalFK.P77
import CriticalFK.P82Smooth

namespace CriticalFK.P162

/-- The reference-walk limit from the earlier disk recursion alone.
The analytic inputs and E5.1 are discharged through the completed Section 3
and P161 proofs; no volume LLT or unproved probability theorem is used. -/
theorem L5_10e_of (h1 : CriticalFK.S03.E3_3) : CriticalFK.S08.L5_10e := by
  have hd := P75.U3_criticalDisk_of h1
  have he := P77.U3_endpoint_of
    (P76.U3_hilbertSetup_of (P76.U3_resolvent_of hd h1)) hd
  exact L5_10e_of_analytic (P161.E5_1_of h1) hd (P82.U3_smooth_of he hd)

end CriticalFK.P162
