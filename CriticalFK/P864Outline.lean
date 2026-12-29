import CriticalFK.P550Plan
import CriticalFK.P532Measurability

/-! P864: the ownership boundary condition and a separation of geometric
ownership from the two intrinsic discrete parts of the chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P864
open I01

/-- A protected compact set does not merely touch a limiting piece. The statements use the form
at one sample, `I01.CleanAt` (`P864.clean_of_regular`). -/
def RegularBuffers {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) : Prop :=
  ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
    eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length,
      ∀ a : Fin B,
        ((spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∩
          b.protection a).Nonempty →
        ((spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∩
          interior (b.protection a)).Nonempty

/-- The repair for deterministic buffers; it follows from `P550.Gap1` (`P864.regular_of_gap1`). -/
def RegularGap1 : Prop :=
  I01.FiniteFanRealization →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → RegularBuffers p b → ∀ᵐ ω ∂p.law,
        P550.RetentionSupport p b ω → P550.SupportedCharts p b ω (fun _ => True)

abbrev BoundaryType := List (List (Option ℕ)) × List (List (ℕ × ℤ)) ×
  List (List SlotRowQuery)

def boundaryType (c : FiniteChartCode) : BoundaryType := (c.ports, c.transports, c.rows)

theorem chart_ext {c d : FiniteChartCode} (hk : c.key = d.key)
    (hg : c.groups = d.groups) (ht : boundaryType c = boundaryType d) : c = d := by
  cases c
  cases d
  simp_all [boundaryType]

/-- Fixed schedule: neither the keys nor this assertion reads a buffer. -/
def KeysStable : Prop :=
  I01.FiniteFanRealization →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
      eventuallyAdmissible p ω h m →
        ∃ k, ∀ᶠ j in atTop, chartMarkKeys (p.finite j ω) h = k

/-- Fixed groups: no geometric ownership assertion is made here. -/
def BoundariesStable : Prop :=
  I01.FiniteFanRealization →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ h g, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
      eventuallyAdmissible p ω h m → ∃ t, ∀ᶠ j in atTop,
        boundaryType (finiteChartCode (p.finite j ω) (p.scale j) h m g) = t

/-- The geometry is separate from the intrinsic key and interface readers. -/
def OwnershipStable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law, CleanAt p b ω → ∀ h, ∀ᵐ m ∂mosaicMarkLaw,
          eventuallyAdmissible p ω h m →
            ∃ g, ∀ᶠ j in atTop, retentionGroups p b j ω h m = g

/-- Incoming retention with only the geometric grouping stabilized. -/
def GroupedSupport {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω) : Prop :=
  ∃ h : ℕ, ∃ E : Set MosaicMarks,
    MeasurableSet E ∧ S12.positiveChartSupport mosaicMarkLaw E ∧
      ∀ m ∈ E, eventuallyAdmissible p ω h m ∧
        (limitRetention p b ω h m).Complete b ∧
        (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω h m) a) ∧
        (∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b ∧
          finiteProtectionCovered p b j ω h m) ∧
        ∃ g, ∀ᶠ j in atTop, retentionGroups p b j ω h m = g

/-- Localization of the ownership. For arbitrary separated buffers it was the open obstruction; at a
clean sample it is proved (`P864.groupsLocalized_of`). It does not assert anything about keys, ports,
transports, or row queries. -/
def GroupsLocalized : Prop :=
  I01.FiniteFanRealization →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law,
        CleanAt p b ω → P550.RetentionSupport p b ω → GroupedSupport p b ω

end CriticalFK.P864
