import CriticalFK.P526
import CriticalFK.P526Life
import CriticalFK.P1259Exists

/-! P526: the endpoint modulus for the recursion which starts at a central loop. All other hypotheses are named
statements of the map. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526

theorem U10_10_contradiction_repaired
    (heq : ∀ (n : ℕ) (x : I01.FiniteSample n), I01.sphereTrunks x = P1259.sphereTrunks x)
    (hE : I01.CommonExtractionExists) (hR : I01.P9_9) (hP : I01.P8_5)
    (hM : S02.P2_16) (hT : I01.TrunkRealization)
    (hA : I01.U10_10_approximation) (hTr : I01.U10_10_trunks) (hN : I01.U10_10_nonconstant)
    (hO : I01.U10_10_circuits) (hS : S19.P10_6) (hJ : S19.L10_7)
    (h1 : S09.C5_19) (h2 : S09.IntrinsicLengthCorrect) (h3 : S02.T1_1) (h4 : S08.P5_9) :
    I01.U10_10_contradiction := by
  have hlife : Lifetimes := by
    have h := lifetimes_central (P1259.CentralExists_of h1 h2 h3 h4) hS hJ
    have e : @I01.sphereTrunks = @P1259.sphereTrunks := by funext n x; exact heq n x
    have h' : LifetimesOf @I01.sphereTrunks := by rw [e]; exact h
    exact h'
  exact U10_10_contradiction_core hE hR hP (fun ξ D hD => hM.1 ξ D hD) hT hA hTr hN hO
    hlife (lowerAE_of hP hM)

end CriticalFK.P526
