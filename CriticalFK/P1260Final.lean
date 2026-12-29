import CriticalFK.P1260

/-! P1260: `P508.Gap8` for the official text; `I01.rootBalancedCodes` starts at a central loop since the second exchange of the definitions. -/
theorem CriticalFK.P1260.Gap8_of (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect) (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S08.P5_9) (h5 : CriticalFK.I01.E9_13_actual) : CriticalFK.P508.Gap8 :=
  CriticalFK.P1260.Gap8_of_switch (fun _ _ => rfl) h1 h2 h3 h4 h5

#print axioms CriticalFK.P1260.Gap8_of
