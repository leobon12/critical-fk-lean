import CriticalFK.P1259

/-! P1259: `P508.Gap7` for the recursion which starts at a central loop. -/
namespace CriticalFK.P1259

theorem Gap7_of (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect)
    (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S08.P5_9) : CriticalFK.P508.Gap7 :=
  Gap7_repaired h1 h2 h3 h4

#print axioms Gap7_of
end CriticalFK.P1259
