import CriticalFK.P445Volume
import CriticalFK.P445Reservoir
import CriticalFK.P70
import CriticalFK.P72Final
import CriticalFK.P73Proofs
import CriticalFK.P74Inverse
import CriticalFK.P74Kernel
import CriticalFK.P75SpectralIdentification
import CriticalFK.P76ResolventFromRecursion
import CriticalFK.P76Hilbert
import CriticalFK.P77
import CriticalFK.P81
import CriticalFK.P82Smooth
import CriticalFK.P83Fourier
import CriticalFK.P83Local

/-! P445: the finished steps of Section 3 put together give E3.8 without
hypotheses, hence U7.4-reservoir without hypotheses. -/

namespace CriticalFK.P445

theorem E3_8_proved : CriticalFK.S03.E3_8 := by
  have h33 := P73.E3_3_of
  have hcd := P75.U3_criticalDisk_of h33
  have hend := P77.U3_endpoint_of (P76.U3_hilbertSetup_of (P76.U3_resolvent_of hcd h33)) hcd
  have h37 := P81.E3_7_of (P81.U3_densityLimit_of hcd hend) hcd
  have him := P74.U3_inverseMoment_of (P74.U3_peelingKernel_of h33)
    (P82.U3_smooth_of hend hcd) hcd
  have h32 := P72.E3_2_of P70.U3_tutte_of P71.U3_disk_of P73.U3_gasketWeights_of
  exact P83.E3_8_of h37 (P83.U3_fourier_of h32 h33 hcd h37 him)

theorem U7_4_reservoir_of : CriticalFK.S13.U7_4_reservoir :=
  U7_4_reservoir_of_E3_8 E3_8_proved

end CriticalFK.P445
