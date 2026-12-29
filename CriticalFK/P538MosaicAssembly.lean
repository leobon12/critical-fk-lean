import CriticalFK.P538Stars
import CriticalFK.I01StatementsCoupling

/-! The geometric part of mosaic convergence is proved. These two scalar
obligations isolate exactly what is still needed on the given primary input.
The assembly is not a proof of either obligation. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P538
open I01

def MosaicAreaLimits : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsPrimaryExtraction p →
    ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
      eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length,
        Tendsto (fun j => retainedArea p j ω h m i) atTop
          (𝓝 (liminf (fun j => retainedArea p j ω h m i) atTop))

def MosaicPerimeterLimits : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsPrimaryExtraction p →
    ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
      eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length,
        Tendsto (fun j => retainedPerimeter p j ω h m i) atTop
          (𝓝 (liminf (fun j => retainedPerimeter p j ω h m i) atTop))

theorem mosaicLimits_assemble (hA : MosaicAreaLimits) (hP : MosaicPerimeterLimits) :
    MosaicLimitsExist := by
  intro Ω _ p hp h
  filter_upwards [retainedGeometry_limits p hp h, hA Ω p hp h, hP Ω p hp h]
    with ω hg ha hl
  filter_upwards [hg, ha, hl] with m hg ha hl
  intro hm i hi
  exact ⟨(hg hm i hi).1, (hg hm i hi).2, ha hm i hi, hl hm i hi⟩

end CriticalFK.P538
