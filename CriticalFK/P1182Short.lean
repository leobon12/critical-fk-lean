import CriticalFK.P1182Cross
import CriticalFK.P1182Parents

/-! P1182: `P1017.Gap2` from ONE open piece of its own, `P1182.Gap2` (transfer from two disks to
the sphere), STAR and pieces of the main plan P801. Replaces the seven pieces of P1070Plan. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace CriticalFK.P1182
open S10

theorem Gap2_short (g2 : P1182.Gap2)
    (hs : P1014.Gap1) (h6 : P801.Gap6) (h7 : P801.Gap7) (h8 : P801.Gap8) (h9 : P801.Gap9)
    (hM : S43.WholePlaneMobius) (hD : S10.U6_1c_disk)
    (hA : ∀ p Q, P203.PreliminaryCoupling43 p Q → PreliminaryCoupling p Q) :
    P1017.Gap2 :=
  Gap2_plan Gap1_of g2 Gap3_of hs h6 h7 h8 h9 hM hD hA

end CriticalFK.P1182
