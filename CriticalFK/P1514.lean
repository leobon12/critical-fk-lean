import CriticalFK.P1514Late
import CriticalFK.P1160
import CriticalFK.P1159Law
import CriticalFK.P1341Base
import CriticalFK.P548Plan

/-! P1514: `P548.Gap2`. If all pieces are valid from some stage on and the mosaic is admissible infinitely often, it is
admissible from some stage on, for maps of random and of exact size. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1514
open I01 P1374 P1160

/-- `Base` and good nodes at almost every sample, for both kinds of extractions. -/
theorem typical_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, Base p ω ∧ ∀ A, Good (P1160.val (p.limit ω) A) := by
  rcases hp with hp | ⟨n, hp⟩
  · filter_upwards [P1341.tame_ae h1 h3 ⟨hp, hm⟩,
      P1159.raw_has (Q := Good) (fun _ _ _ _ _ _ _ hq hr s a n d => fan_good hq hr s a n d) (fun μ _ => good_null μ) h1 h3 ⟨hp, hm⟩]
      with ω a b
    exact ⟨a.base, b⟩
  · exact exact_base h1 h3 hp

/-- **Gap2 of P548**, from the existence of the tree and the fan theorem of Section 4.8. -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P548.Gap2 := by
  intro Ω _ p hp hm h
  have pp : IsProbabilityMeasure p.law := by
    rcases hp with hp | ⟨n, hp⟩
    · exact hp.2.2.1.1
    · exact hp.2.2.2.1.1
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hp with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hb := typical_ae h1 h3 hp hm
  filter_upwards [hb, Measure.ae_ae_of_ae_prod (quiet_ae mt (hb.mono fun ω h => h.2))] with ω a b
  filter_upwards [b] with m c hV hA
  exact admissible_ev ⟨a.1, a.2, c, hV⟩ hA

end CriticalFK.P1514
#print axioms CriticalFK.P1514.Gap2_of
