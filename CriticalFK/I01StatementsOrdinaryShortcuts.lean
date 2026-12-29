import CriticalFK.I01StatementsOrdinary
import CriticalFK.I01StatementsPassageRetests
import CriticalFK.I01DefsOrdinaryProposals

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.I01

/-- The quantitative cover input used by L9.5, pp.159--161.
from: P8_1, L7_21, L8_8, U9_uniform_atoms, U9_uniform_tolerance.
This strengthens OrdinaryExtractionInput: its unspecified alpha and q do
not supply the owner's required alpha=1/10 and q<1/8. -/
def OrdinaryShortcutInput : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ q a b : ℝ, 0 < q ∧ q < 1/8 ∧ 0 < a ∧ 0 < b ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
        S17.ExtractionInput x.val.law (x.val.passage ξ.val) (x.val.metric ξ D)
          shellGeometry prototypeShell ξ.val (1/10) q a b

/-- Actual absence-of-shortcuts shell transfer, pp.160--161.
from: P8_1, L8_8, OrdinaryShortcutInput, U9_rectangle_cut,
shortcut_event_measurable. No success probability is an extraction clause. -/
def ShortcutTransfer_actual : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
      S17.ShortcutTransfer x.val.law (x.val.passage ξ.val) (x.val.metric ξ D)
        shellGeometry prototypeShell ξ.val (1/10)

/-- L9.5, pp.160--161, actual finite-map extraction. The optima below use
the same single ordinary law as comparisonOf; no invented ComparisonInput
is quantified here. from: L9_5_density, OrdinaryShortcutInput,
ShortcutTransfer_actual. -/
def L9_5_density_actual : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (x : OrdinaryExtractions Ω), (x.val.passage ξ.val 0).DivergingUnits →
      ∀ c C c₁ : ℝ≥0,
        S18.lowerOptimum (S17.finiteLower x.val.law
          (x.val.passage ξ.val 0) (x.val.metric ξ D)) = c →
        S18.upperOptimum (S17.finiteUpper x.val.law
          (x.val.passage ξ.val 0) (x.val.metric ξ D)) = C → c < c₁ → c₁ < C →
        ∃ d δ p : ℝ, 0 < d ∧ 0 < δ ∧
          d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 ∧
          0 < p ∧ p < 1 ∧ ∀ᶠ N in atTop,
            S17.ShortcutDensity x.val.law (x.val.passage ξ.val) (x.val.metric ξ D)
              shellGeometry prototypeShell d δ c₁ p (1/2) 0 N

theorem L9_5_density_actual_of (h : L9_5_density)
    (hi : OrdinaryShortcutInput) (ht : ShortcutTransfer_actual) :
    L9_5_density_actual := by
  intro ξ D hD Ω _ _ x hu c C c₁ hc hC hcc hcc'
  obtain ⟨q,a,b,hq,hq',ha,hb,hin⟩ := hi ξ D hD
  exact h Ω prototypeChart.1 (fun _ => WalkCode) x.val.law
    (x.val.passage ξ.val) (x.val.metric ξ D) shellGeometry prototypeShell
    ξ.val q a b ξ.property hq hq' ha hb (hin Ω x) hu
    (ht ξ D hD Ω x) c C c₁ hc hC hcc hcc'

/-- The same probability measure and optima appear in the S18 adapter. -/
theorem ordinary_lowerOptimum {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :
    (x.comparison ξ D).c 0 = S18.lowerOptimum
      (S17.finiteLower x.law (x.passage ξ.val 0) (x.metric ξ D)) := by
  simp only [OrdinaryData.comparison, S18.comparisonOf, S18.ComparisonInput.c,
    S18.lowerFactor, Set.mem_singleton_iff, forall_eq]
  apply congrArg S18.lowerOptimum
  funext a
  simp only [S17.finiteLower, eq_comm]

theorem ordinary_upperOptimum {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :
    (x.comparison ξ D).C 0 = S18.upperOptimum
      (S17.finiteUpper x.law (x.passage ξ.val 0) (x.metric ξ D)) := by
  simp only [OrdinaryData.comparison, S18.comparisonOf, S18.ComparisonInput.C,
    S18.upperFactor, Set.mem_singleton_iff, forall_eq]
  apply congrArg S18.upperOptimum
  funext a
  simp only [S17.finiteUpper, eq_comm]

end CriticalFK.I01
