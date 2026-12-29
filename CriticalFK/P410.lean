import CriticalFK.P419
import CriticalFK.S21StatementsRecords

/-! The independent forward-origin shell estimate.

P419 proves the identical forward-origin specialization by iterating the
raw one-sided shell bounds. Its proof uses neither the auxiliary-charge
estimate nor equality, chunk, or forced-move estimates. No named statement
is assumed here.
-/

namespace CriticalFK.P410

/-- U11.3-OriginShell, p.204, with its exact skeleton conclusion. -/
theorem U11_3_OriginShell_of : CriticalFK.S21.U11_3_OriginShell :=
  P419.L11_12_origin_of

example : CriticalFK.S21.U11_3_OriginShell := U11_3_OriginShell_of

#print axioms U11_3_OriginShell_of

end CriticalFK.P410
