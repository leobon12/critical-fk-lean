import CriticalFK.P526Final

/-! P526: the modulus contradiction with the repaired start of the recursion. -/
namespace CriticalFK.P526

theorem U10_10_contradiction_of (hE : I01.CommonExtractionExists) (hR : I01.P9_9) (hP : I01.P8_5)
    (hM : S02.P2_16) (hT : I01.TrunkRealization) (hA : I01.U10_10_approximation) (hTr : I01.U10_10_trunks)
    (hN : I01.U10_10_nonconstant) (hO : I01.U10_10_circuits) (hS : S19.P10_6) (hJ : S19.L10_7) (h1 : S09.C5_19)
    (h2 : S09.IntrinsicLengthCorrect) (h3 : S02.T1_1) (h4 : S08.P5_9) : I01.U10_10_contradiction :=
  U10_10_contradiction_repaired (fun _ _ => rfl) hE hR hP hM hT hA hTr hN hO hS hJ h1 h2 h3 h4

#print axioms U10_10_contradiction_of
end CriticalFK.P526
