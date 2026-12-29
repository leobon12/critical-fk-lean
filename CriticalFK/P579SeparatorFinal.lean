import CriticalFK.H19Stars
import CriticalFK.P1488Close
import CriticalFK.P1927Tips
import CriticalFK.P1931
import CriticalFK.P1930
import CriticalFK.P1494Official
import CriticalFK.P1487
import CriticalFK.P1492
import CriticalFK.P1928
import CriticalFK.P1929

/-! `I01.SeparatorTransfer_actual` (Lemma 10.16, comparison of two maps with the same local picture) from its proved pieces. -/
noncomputable section
namespace CriticalFK.P579

theorem SeparatorTransfer_actual_final : CriticalFK.I01.SeparatorTransfer_actual :=
  H19.SeparatorTransfer_actual_repaired P1487.GapDrawing_of P1492.GapPlain_of
    (P1488.GapHelped_of_pieces P1929.GapCurve_of P1930.GapOrdinary_of P1928.GapCompletion_of P1927.GapBlocks_of P1931.GapSeam_of)
    P1494.GapTransfer_official

end CriticalFK.P579
#print axioms CriticalFK.P579.SeparatorTransfer_actual_final
