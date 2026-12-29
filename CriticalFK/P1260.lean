import CriticalFK.P1260Main
import CriticalFK.P1259

/-! P1260: `P508.Gap8` for the recursion started at a central loop, and the way back to the constant `P508.Gap8` itself. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1260
open I01

/-- The text of `P508.Gap8` after the repair of `I01.rootBalancedCodes`; of
`I01.U10_10_trunks` only the first clause is used. -/
def Gap8 : Prop := I01.L10_3 → S19.P10_6 → S19.L10_7 → TrunkDecay centralRule →
  ∀ η > 0, ∀ ε > 0, ∃ K : ℕ, ∀ᶠ n in atTop,
    finiteLaw n (coarseCover centralRule n ε K)ᶜ ≤ ENNReal.ofReal η

/-- **`P508.Gap8` for the repaired `rootBalancedCodes`.** -/
theorem Gap8_repaired (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect)
    (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S08.P5_9) (h5 : CriticalFK.I01.E9_13_actual) :
    CriticalFK.P1260.Gap8 :=
  fun _ hP hL hT => covering_core (P1259.CentralExists_of h1 h2 h3 h4) h5 hP hL hT

/-- The first clause of `I01.U10_10_trunks`, read by membership in the list of codes. -/
theorem trunkDecay_of {S : StartRule}
    (hs : ∀ (n : ℕ) (x : FiniteSample n), sphereCodes S x = sphereBalancedCodes x)
    (h : I01.U10_10_trunks) : TrunkDecay S := by
  obtain ⟨β, hβ, h⟩ := h.1
  refine ⟨β, hβ, fun η hη => ?_⟩
  obtain ⟨C, hC, h⟩ := h η hη
  refine ⟨C, hC, h.mono fun n hn => (measure_mono ?_).trans hn⟩
  rintro x ⟨z, hz, h⟩
  rw [hs] at hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hj : i < (sphereTrunks x).length := by
    simpa only [sphereTrunks, List.length_map] using hi
  have he : (sphereTrunks x)[(⟨i,hj⟩ : Fin _)] = originalTrunk x.1 (sphereBalancedCodes x)[i] := by
    exact List.getElem_map _
  refine ⟨⟨i, hj⟩, ?_⟩
  change ∃ u ∈ _, ∃ v ∈ _, _ < S19.primalDistance x.1
    (siteDart n (blueRepresentative x.1 ((sphereTrunks x)[(⟨i,hj⟩ : Fin _)].curve u)))
    (siteDart n (blueRepresentative x.1 ((sphereTrunks x)[(⟨i,hj⟩ : Fin _)].curve v)))
  rw [he]
  exact h

/-- With the present definition `hs` is not provable. -/
theorem Gap8_of_switch
    (hs : ∀ (n : ℕ) (x : FiniteSample n), I01.rootBalancedCodes x = P1259.rootBalancedCodes x)
    (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect)
    (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S08.P5_9) (h5 : CriticalFK.I01.E9_13_actual) :
    CriticalFK.P508.Gap8 := by
  have hc : ∀ (n : ℕ) (x : FiniteSample n), sphereCodes centralRule x = sphereBalancedCodes x := by
    intro n x
    unfold sphereCodes sphereBalancedCodes
    rw [rootCodes_central, hs]
  intro h6 h7 h8 h9 η hη ε hε
  obtain ⟨K, hK⟩ := Gap8_repaired h1 h2 h3 h4 h5 h6 h7 h8 (trunkDecay_of hc h9) η hη ε hε
  refine ⟨K, hK.mono fun n hn => ?_⟩
  have he : P508.coarseCover n ε K = coarseCover centralRule n ε K := by
    ext x
    rw [P1256.mem_coarseCover, ← hc]
    rfl
  rw [he]; exact hn

#print axioms Gap8_repaired
#print axioms Gap8_of_switch
end CriticalFK.P1260
