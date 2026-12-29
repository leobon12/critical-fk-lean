import CriticalFK.P599Close

/-! Piece 5 of Lemma 7.24 for families. -/
namespace CriticalFK.P1472

theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P599.Gap5 :=
  P599.Gap5_of h1 h3 hT hC h9

end CriticalFK.P1472
