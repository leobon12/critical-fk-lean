import CriticalFK.P969Restrict
import CriticalFK.P969Lift
import CriticalFK.P551Plan

/-! P969: `P551.Gap8` from `I01.MosaicLimitsExist` and from the assertion that validity of the pieces of a mosaic is
eventually constant, which is `P548.Gap1` (P1513). -/
noncomputable section
open MeasureTheory Filter
namespace CriticalFK.P969
open I01

theorem rawTransport_of (hm : I01.MosaicLimitsExist)
    (hv : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
      IsPrimaryExtraction p → HasMosaicLimits p → ValidSettles p) : P551.Gap8 := by
  intro Ω _ x hx r hr
  have h := raw_restrict hm (hv Ω x.primary hx.1.1.1 hx.1.1.2) hx hr
  exact ⟨h, raw_tape h, P551.sameRawStages_comp (P551.sameRawStages_restrict x hx r) (stages_tape h)⟩

end CriticalFK.P969
