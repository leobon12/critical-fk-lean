import CriticalFK.P1434Contacts
import CriticalFK.I01StatementsTrunks

/-! P1434: `I01.U10_10_nonconstant` (corrected text, size by size) from named statements. -/
namespace CriticalFK.P1434

theorem U10_10_nonconstant_of (hP : S19.P10_6) (hL : S19.L10_7) (h1 : S09.C5_19)
    (h2 : S09.IntrinsicLengthCorrect) (h3 : S02.T1_1) (h4 : S08.P5_9) (h5 : S03.E3_1b)
    (h6 : I01.CommonExtractionExists) (h7 : I01.P8_5) (h8 : ST4.T1_1) : I01.U10_10_nonconstant :=
  Nonconstant_of hP hL h1 h2 h3 h4 h5 h6 h7 h8

#print axioms U10_10_nonconstant_of
end CriticalFK.P1434
