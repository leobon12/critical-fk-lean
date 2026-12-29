import CriticalFK.P1382Use

/-! Proposition 8.5 for the maps with a central loop, from the corrected recoupling of p. 124 and the seven gaps of P703. -/
noncomputable section
namespace CriticalFK.P703

theorem P8_5_surface_plan (h0 : CriticalFK.I01.RawDecoratedRecoupling) (h1 : CriticalFK.P703.Gap1)
    (h2 : CriticalFK.P703.Gap2) (h3 : CriticalFK.P703.Gap3) (h4 : CriticalFK.P703.Gap4)
    (h5 : CriticalFK.P703.Gap5) (h6 : CriticalFK.P703.Gap6) (h7 : CriticalFK.P703.Gap7) :
    CriticalFK.I01.P8_5_surface :=
  CriticalFK.P1382.P8_5_surface_of_near h0 h1 h2 h3 h4 h5 h6 h7

end CriticalFK.P703
