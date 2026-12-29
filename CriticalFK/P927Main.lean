import CriticalFK.P927Incoming
import CriticalFK.P927Invalid
import CriticalFK.P463Transport

/-! The universal branch reader of P474, without hypotheses. -/
noncomputable section
namespace CriticalFK.P927

theorem Gap1_of : CriticalFK.P474.Gap1 :=
  gap1_of_repaired (universal_reader_assembly P463.Q13_transport_of
    (offspring_reader_of_incoming tameIncomingReader) invalidMarkReader)

end CriticalFK.P927
