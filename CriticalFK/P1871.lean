import CriticalFK.P1871Companion
import CriticalFK.P1871Law
import CriticalFK.P1437
import CriticalFK.P652
import CriticalFK.P505

/-! P1871: `P1871.Gap2`, the repaired text of `P567.Gap2`: the explicit law of what an ordinary extraction shows. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1871
open I01 P701 P1758
open ST3 (Loop Occurrence occurrenceLoop)

/-- **The repaired `P567.Gap2`.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.I01.MosaicLimitsExist) (h3 : CriticalFK.S08.P5_9)
    (h4 : CriticalFK.S48.LengthAgreement) (h5 : CriticalFK.I01.P8_5_surface)
    (hC : CriticalFK.S02.CLE4SphereLaw) (f : CriticalFK.S48.FanTheorem) (hF : CriticalFK.S48.FanMesh) (hX : CriticalFK.H18.RealizedExists) : CriticalFK.P1871.Gap2 := by
  intro Ω _ x hx
  obtain ⟨Λ, hΛ, ℓ, hℓ, c, hc⟩ := shared_mixed h1 h2 h3 h4 hC P505.FiniteFanRealization_of hF P652.FanExists_of f hX
  obtain ⟨a, ha⟩ := shown_law h1 f P1437.sphere_area_input hC h3 h5 hΛ hx
  have hS : MeasurableSet {w : MarkedTarget | P705.Splits w.2.1.1} := measurable_snd.fst.fst P705.splits_measurable
  have key : ∀ B : Set MarkedTarget, MeasurableSet B → x.law.map (fun ω => markedTarget (x.limit ω) (x.height ω)) B =
      a * c * total ℓ (B ∩ {w | P705.Splits w.2.1.1}) := fun B hB => by
    rw [ha B hB, hc _ (hB.inter hS), mul_assoc]; rfl
  have hP : IsProbabilityMeasure x.law := hx.2.1
  have mm : Measurable fun ω => markedTarget (x.limit ω) (x.height ω) :=
    P705.markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)
  have hone : a * c * total ℓ (univ ∩ {w | P705.Splits w.2.1.1}) = 1 := by
    rw [← key univ .univ, Measure.map_apply mm .univ]; simp
  have h0 : a * c ≠ 0 := fun h => by rw [h, zero_mul] at hone; exact zero_ne_one hone
  have ht : a * c ≠ ∞ := fun h => by
    rw [h] at hone
    by_cases h' : total ℓ (univ ∩ {w | P705.Splits w.2.1.1}) = 0
    · rw [h', mul_zero] at hone; exact zero_ne_one hone
    · rw [ENNReal.top_mul h'] at hone; exact ENNReal.top_ne_one hone
  have hr : 0 < (a * c).toReal := ENNReal.toReal_pos h0 ht
  refine ⟨-4, 5, (a * c).toReal, 1, hr, one_pos, ⟨ℓ, hℓ⟩, fun ℓ' hℓ' => Measure.ext fun B hB => ?_⟩
  rw [key B hB, palm_apply hℓ'.borel hr hB, ENNReal.ofReal_toReal ht, total_same hℓ hℓ' (hB.inter hS)]

end CriticalFK.P1871
#print axioms CriticalFK.P1871.Gap2_of
