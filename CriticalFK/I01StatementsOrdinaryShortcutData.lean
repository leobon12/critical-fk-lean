import CriticalFK.I01DefsOrdinaryShortcutData

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.I01

/-- Endpoint/budget selection for E9.5, p.162. from: D9_1_closed_records,
L9_5_density_actual, shortcut_event_measurable, analytic selection and Borel
versions on the standard-Borel ordinary carrier. No cutoff probability is
required to obtain this version. -/
def OrdinaryShortcutSelection : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (x : OrdinaryExtractions Ω), ∀ d δ : ℝ, 0 < d → 0 < δ →
      d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 →
      ∀ (c₁ : ℝ≥0) (i : ℤ),
        NullMeasurableSet (ordinaryShortcutEvent x.val ξ D d δ c₁ i) x.val.law ∧
        OrdinaryShortcutSelectionSpec x.val ξ D d δ c₁ i
          (ordinaryShortcutDatum x.val ξ D d δ c₁ i)

/-- The common prototype cutoffs used before E9.5 is spatially placed,
p.162. from: OrdinaryShortcutSelection, P8_9, L2_10, fixed-width face
separation and compact internal-diameter tightness. The constants are uniform
over all integer labels, including the later selected good labels. Lengths
here are prototype lengths; they are not multiplied by w_i. -/
def OrdinaryShortcutCutoffs : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (x : OrdinaryExtractions Ω), ∀ d δ : ℝ, 0 < d → 0 < δ →
      d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 →
      ∀ (c₁ : ℝ≥0) (p : ℝ), 0 < p → p < 1 →
        ∃ a A : ℝ, 0 < a ∧ a < A ∧ ∀ i : ℤ,
          ENNReal.ofReal p ≤ x.val.law (ordinaryShortcutEvent x.val ξ D d δ c₁ i) →
          NullMeasurableSet (robustPrototypeShortcutRaw x.val ξ D d δ c₁ a A i)
            x.val.law ∧
          ENNReal.ofReal (p/2) ≤
            x.val.law (robustPrototypeShortcut x.val ξ D d δ c₁ a A i)

end CriticalFK.I01
