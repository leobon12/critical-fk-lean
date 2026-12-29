import CriticalFK.P550Support
import CriticalFK.P550Incidence
import CriticalFK.I01StatementsPrimary
import CriticalFK.P532Coordinates
import CriticalFK.P1629Unit

/-! Four separate refinement obligations for the finite compiler. Each is a
closed conditional lemma about an incoming support witness; none assumes
another gap. Refinements may change the schedule, but must retain positive
measurable support, both completeness clauses, and both coverage clauses.
The final two algebraic steps are already proved in P550Frames/P550Support.
All gaps speak of random size and of exactly n edges at once (K36, P1629); Lemma 7.6 for exactly n edges is
`P1629.unit_retention`, null events of the limit pass to exact size by `P1159.exact_has`, `P964.exact_bound`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P550
open I01

/-- Stabilize the geometric chart on a positive measurable set of marks.
Use the incoming L7.6 witness, PrimaryLabels, HasMosaicLimits, and the
finite discrete readers in I01DefsSlotChart/I01DefsChartCompiler.
Localize away from target and jump boundaries before taking the eventual code; the ownership
boundary is excluded by `CleanAt`, which gives constant groups by `P864.ownershipStable_of`. P532Measurability supplies fixed-sample mark measurability.
No affine rows or coordinate independence are requested. -/
def Gap1 : Prop :=
  I01.FiniteFanRealization →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law,
        CleanAt p b ω → RetentionSupport p b ω → SupportedCharts p b ω (fun _ => True)

/-- Normalize the finite history so its size and terminal rows are affine.
Start from the supplied stable support, expose each needed birth and shared
prefix once, partition rings completely, and propagate cycle sizes by
the exact S08/I01 slot operations. P532.D7_7_of handles the direct axes.
Prove RowCompiles on EVERY realization of the selected code; preserve
positive support and code stability under refinement. -/
def Gap2 : Prop :=
  I01.FiniteFanRealization → I01.D7_7 → I01.U7_6a →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law,
        SupportedCharts p b ω (fun _ => True) → SupportedCharts p b ω SizeRows

/-- Construct the transport expressions by fixed-lift interval counting.
Use I01DefsSlotChart.transportValues and the exact U7.6a operations;
propagate unchanged slots through splits, rotations and sweep offsets.
Refine the supplied chart by the finite orientation/wrap cases, retaining
its size-row formulas and positive stable support. Use S08.bridgeSlots and
S08.faceSlots in S08DefsSlots; thresholds use the same integer reader.
No independence is assumed. -/
def Gap3 : Prop :=
  I01.FiniteFanRealization → I01.U7_6a →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law,
        SupportedCharts p b ω SizeRows →
          SupportedCharts p b ω (fun c => SizeRows c ∧ TransportRows c)

/-- Prove semantic independence while preserving the compiled rows.
Normalize redundant or boundary-degenerate histories; in I01DefsSlotChart
vary the birth marks and integer sizes in actual realizations of one code.
A coordinate frame gives independence by P550.independent_of_frame in
P550Frames; a direct affine-span argument is also allowed. The conclusion
requires independence, not this stronger sufficient certificate.
The output is still positive stable support. -/
def Gap4 : Prop :=
  I01.FiniteFanRealization → I01.U7_6a →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law,
        SupportedCharts p b ω (fun c => SizeRows c ∧ TransportRows c) →
          SupportedCharts p b ω
            (fun c => (SizeRows c ∧ TransportRows c) ∧ c.Independent)

/-- Refine a compilable chart so that inner bases do not disturb any block. THIS IS `P879.AbsorbingRefinement` (P879Repair) with the constant of I01;
it follows from `P879.FreePlaceRefinement` by `P879.absorbingRefinement_of` (P879Places). Refine near one generic
place of every chunk which touches no protected set: the pieces which consume the two sides there become
small, so they touch no protected set either; then one inner base at that place changes no reading of a block
(`column_mem_of_pair`). The refined schedule has new pieces, so `CleanAt` is asked here too. -/
def Gap5 : Prop :=
  I01.FiniteFanRealization → I01.U7_6a →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law,
        CleanAt p b ω → SupportedCharts p b ω FiniteChartCode.Compilable →
          SupportedCharts p b ω (fun c => c.Compilable ∧ c.Absorbs)

theorem FiniteChartCompilation_plan
    (hret : I01.L7_6) (hfan : I01.FiniteFanRealization) (hinc : I01.U7_6a)
    (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) :
    I01.FiniteChartCompilation := by
  intro Ω _ p hp hm B b hb
  have hR : ∀ᵐ ω ∂p.law, RetentionSupport p b ω :=
    hp.elim (fun h => hret.1 Ω p ⟨h, hm⟩ B b hb) fun ⟨_, h⟩ => P1629.unit_retention h hm b hb
  filter_upwards [hR,
    g1 hfan Ω p hp hm B b hb,
    g2 hfan P532.D7_7_of hinc Ω p hp hm B b hb,
    g3 hfan hinc Ω p hp hm B b hb,
    g4 hfan hinc Ω p hp hm B b hb,
    g5 hfan hinc Ω p hp hm B b hb] with ω hR h1 h2 h3 h4 h5 hω
  obtain ⟨h, E, hE, hpos, hc⟩ := h5 hω (SupportedCharts.mono p b ω (h4 (h3 (h2 (h1 hω hR)))) fun c hc =>
    ⟨hc.2, rows_of_parts c hc.1.1 hc.1.2⟩)
  exact ⟨h, E, hE, hpos, fun m hm => by
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := hc m hm
    exact ⟨c, h1, h2, h3⟩⟩

#check (U7_9b_actual_of : I01.U7_9b_actual)
#print axioms U7_9b_actual_of
#print axioms FiniteChartCompilation_plan

end CriticalFK.P550
