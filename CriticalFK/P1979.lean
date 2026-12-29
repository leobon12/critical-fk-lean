import CriticalFK.P1979Last
import CriticalFK.P1979Sides
import CriticalFK.P1941
import CriticalFK.P1943
import CriticalFK.P1944Final
import CriticalFK.P1946Final
import CriticalFK.P1964
import CriticalFK.P1965
import CriticalFK.P1966
import CriticalFK.P1967Final
import CriticalFK.P1968
import CriticalFK.P1969
import CriticalFK.P1970

/-! P1979: **the exploration for maps with exactly n edges.** All pieces of the plans P1854 and P1942 which have a proof are put in; what is left as a hypothesis
are named earlier statements and `P1942.Gap1` (P1963). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open I01 S08 S48 P1637

/-- **There is a pair of fans of area one with a kernel of records for which the sphere has the exploration of K13.** -/
theorem UnitRealizedSome_closed (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock) (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_dense) (h8 : CriticalFK.S44.R_coupling)
    (h9 : CriticalFK.S44.R_marked) (h10 : CriticalFK.S44.P5_3_mixed) (h11 : CriticalFK.S44.Q13_grid) (h12 : CriticalFK.S09.LabelInput_critical)
    (h13 : CriticalFK.S44.Q16_source) (h14 : CriticalFK.S44.R_jumpNodes) (h15 : CriticalFK.S44.Q13_fork) (h16 : CriticalFK.S44.R_lists)
    (h17 : CriticalFK.S44.Q13_target) (h18 : CriticalFK.S10.P5_7_line) (h19 : CriticalFK.S07.P5_7a) (h20 : CriticalFK.S02.CLE4SphereLaw)
    (h21 : CriticalFK.S10.P6_1) (h22 : CriticalFK.S08.P5_9) (h23 : CriticalFK.S48.LengthAgreement) (h24 : CriticalFK.S43.U6_1a_signs)
    (g : CriticalFK.P1942.Gap1) : CriticalFK.P1979.UnitRealizedSome :=
  UnitRealizedSome_of h22 h20 h21 h14 h1 h3 h4 h5 (P1940.Gap1_of h1 h2 h3 h4 h5) (P1941.Gap2_of h1 h2 h3 h4 h5 h7 h8 h9 h10 h11 h12 h13)
    (P1943.Gap4_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16)
    (P1944.Gap5_of h1 h2 h3 h4 h5 h20 h21 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19) P1946.Gap7_of
    (SidesRecord_of h22 h20 g (P1964.Gap2_of h20 h24 h21) (P1965.Gap3_of h22 h23 h20) (P1966.Gap4_of h22 h20 h21) P1967.Gap5_of (P1968.Gap6_of h21.2.1)
      P1969.Gap7_of P1970.Gap8_of)

/-- What the text with ALL kernels needs beyond this: two kernels of records give one law of tree and sphere. NOT proved, NOT an earlier statement. -/
def KernelsAgree : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z) (h : IsFan Φ)
    (h0 : Φ.start = none) (κ κ' : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)), H23.IsRecordKernel κ → H23.IsRecordKernel κ' →
    unitBuilt Φ h h0 κ = unitBuilt Φ h h0 κ'

/-- The text of the task from the repaired text and `KernelsAgree`. -/
theorem UnitRealizedExists_of (h : CriticalFK.P1979.UnitRealizedSome) (hu : CriticalFK.P1979.KernelsAgree) : CriticalFK.P1979.UnitRealizedExists := by
  obtain ⟨Ω, Z, i1, i2, i3, i4, T, Φ, hf, h0, κ, J, a, b, c⟩ := h
  exact ⟨Ω, Z, i1, i2, i3, i4, T, Φ, hf, h0, a, fun κ' h' => hu Ω Z T Φ hf h0 κ κ' b.record h' ▸ c⟩

end CriticalFK.P1979
#print axioms CriticalFK.P1979.UnitRealizedSome_closed
#print axioms CriticalFK.P1979.UnitRealizedExists_of
