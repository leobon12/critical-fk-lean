import CriticalFK.I01DefsRetention
import CriticalFK.S12StatementsMosaics

/-! Closed finite coordinate statements and the eventual retention formulation.
No finite map is asserted to fit arbitrary separated buffers at a fixed size. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- D7.5, pp.111--112. from: finiteMosaicAdmissible (finite syntax checks). -/
def D7_5 : Prop := ∀ x P h m, finiteMosaicAdmissible x P h m →
  S12.D7_5 (finiteMosaic x P h m)

/-- D7.7, pp.112--113. from: D7_5; the direct coordinate reader and
the exact cyclic ring slicing identity. -/
def D7_7 : Prop := ∀ x P h m, finiteMosaicAdmissible x P h m →
  S12.D7_7 (mosaicSchema (mosaicRequests h)) (mosaicFirstValue x P h m)
    (mosaicOuter x P h m) (mosaicInner x P h m) (mosaicCoordinates x P h m)

/-- Marked chart measurability, pp.111--112. from: FiniteFanRealization,
D7_1_borel, U7_5a. Null measurability is retained for geometric tests. -/
def MosaicMeasurability : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → ∀ h,
    ∀ᵐ ω ∂p.law, NullMeasurableSet {m | eventuallyAdmissible p ω h m} mosaicMarkLaw

/-- L7.6 retention, p.112. Actual specialization with the finite-index
quantifier made explicit; see I01-GAPS. from: L7_2_mesh, U7_3a_actual,
U7_5a, HasMosaicLimits, S09.P5_16, S10.P6_7, S10.L6_8. -/
def L7_6_retention_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere),
    b.Separated → ∀ᵐ ω ∂p.law, ∃ h : ℕ, ∃ A : Set MosaicMarks,
      MeasurableSet A ∧ S12.positiveChartSupport mosaicMarkLaw A ∧
      ∀ m ∈ A, eventuallyAdmissible p ω h m ∧
        (limitRetention p b ω h m).Complete b ∧
        (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω h m) a) ∧
        ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b ∧
          finiteProtectionCovered p b j ω h m

/-- L7.6 reservoir, p.112. A positive-area nuisance terminal survives in the
specified open reserve, eventually at the finite level as well. Freshness of
its interior is a separate S13 obligation. from: L7_6_retention_actual,
S09.P5_18, S10.P6_7, S10.L6_8, HasMosaicLimits. -/
def L7_6_reservoir_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere),
    b.Separated → ∀ᵐ ω ∂p.law, ∀ U : Set ST1.Sphere,
      IsOpen U → U.Nonempty → U ⊆ reserveRegion b →
      ∃ h : ℕ, ∃ A : Set MosaicMarks,
        MeasurableSet A ∧ S12.positiveChartSupport mosaicMarkLaw A ∧
        ∀ m ∈ A, eventuallyAdmissible p ω h m ∧
          (limitRetention p b ω h m).Complete b ∧
          (limitRetention p b ω h m).Reservoir U ∧
          (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω h m) a) ∧
          ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b ∧
            (finiteRetention p b j ω h m).Reservoir U ∧
            finiteProtectionCovered p b j ω h m

/-- L7.6, p.112. from: L7_6_retention_actual, L7_6_reservoir_actual. -/
def L7_6 : Prop := L7_6_retention_actual ∧ L7_6_reservoir_actual

theorem D7_5_of : D7_5 := by
  intro x P h m hm
  exact ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1⟩

theorem L7_6_of (h : L7_6_retention_actual) (h' : L7_6_reservoir_actual) : L7_6 :=
  ⟨h,h'⟩

end CriticalFK.I01
