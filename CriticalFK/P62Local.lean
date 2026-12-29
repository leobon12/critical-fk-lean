import CriticalFK.P62Reference
import CriticalFK.P62Radius

noncomputable section
namespace CriticalFK.P62

/-- The local critical chaos theorem, with precisely the outstanding named inputs. -/
theorem E2_1_of (hA : CriticalFK.S31.A3_Masses)
    (hE : CriticalFK.S31.E1_Existence) (hSH : CriticalFK.S31.E3_SH)
    (hN : CriticalFK.S31.F1_NoAtoms) (hF : CriticalFK.S31.F3_FullSupport) :
    CriticalFK.S01.E2_1 := by
  have hR := R0_ReferenceSelection_of hE
  exact CriticalFK.S31.E2_1_of hE hN hF hR
    (R0_SelectorIdentification_of hE) (R1_SignedRadius_of hA hE hSH)

/-- The Seneta–Heyde and additive-zero limits for the original selector. -/
theorem U2_1_SHZero_of (hA : CriticalFK.S31.A3_Masses)
    (hE : CriticalFK.S31.E1_Existence) (hSH : CriticalFK.S31.E3_SH) :
    CriticalFK.S01.U2_1_SHZero :=
  CriticalFK.S31.U2_1_SHZero_of
    (R0_SelectorIdentification_of hE)
    (R1_SignedRadius_of hA hE hSH)

end CriticalFK.P62

#print axioms CriticalFK.P62.R0_ReferenceSelection_of
#print axioms CriticalFK.P62.R0_SelectorIdentification_of
#print axioms CriticalFK.P62.R1_SignedRadius_of
#print axioms CriticalFK.P62.E2_1_of
#print axioms CriticalFK.P62.U2_1_SHZero_of
