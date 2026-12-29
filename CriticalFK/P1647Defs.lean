import CriticalFK.P1645Defs

/-! P1647: what the transports out of sweeps need besides the tame readings `P1645.SeenTame`: whether the active slot at one
cut is an old slot at another cut. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1647
open I01 S08 P965

/-- The active slot at the cut `u` is an entry of the side `s` at the cut `t`, at the height where that side ends at `u`. -/
def OldTop (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t u : MosaicTime) (s : F14.Side) : Prop :=
  ∃ z w, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z ∧
    mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w ∧
    (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active

/-- Whether the active slot at one cut is old at another cut settles. -/
def TopsFixed : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∀ n t u s, IsCut h n t → IsCut h n u →
        Fixed fun j => OldTop (p.finite j z.1) (p.scale j) h z.2 n t u s

end CriticalFK.P1647
