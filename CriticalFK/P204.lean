import CriticalFK.P204Reduction
import CriticalFK.P204Bookkeeping
import CriticalFK.P204Windows
import CriticalFK.P204Slit
import CriticalFK.P204Regularity
import CriticalFK.P204ArmSupport
import CriticalFK.P204PrefixMeasure
import CriticalFK.P204StoppedReadout
import CriticalFK.P204StoppedGeometry

/-! Partial results for P204. The initial and stopped prescriptions remain
open; the theorem below only assembles them when supplied as named inputs. -/

namespace CriticalFK.P204

/-- Assembly of the two separately scheduled clauses of Lemma 6.2. -/
theorem L6_2_of (h1 : CriticalFK.S10.L6_2_initial)
    (h2 : CriticalFK.S10.L6_2_prefix) : CriticalFK.S10.L6_2 :=
  ⟨h1, h2⟩

end CriticalFK.P204
