import CriticalFK.P495RoundAreaTest
import CriticalFK.P495MatchingCongr
import CriticalFK.P495SeamedArea

/-! P495: the colored round area test agrees with the area transport and is stable. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem levyProkhorov_map_le_uniform {X Y : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ z, dist (f z) (g z) < δ) :
    levyProkhorovEDist (μ.map f) (μ.map g) ≤ ENNReal.ofReal δ := by
  have he : {z | ENNReal.ofReal δ ≤ edist (f z) (g z)} = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro z hz
    change ENNReal.ofReal δ ≤ edist (f z) (g z) at hz
    rw [edist_dist] at hz
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (h z))) hz
  have hh := GMCTilings.Limit.levyProkhorovEDist_map_le_of_coupling_max
    hf.aemeasurable hg.aemeasurable (P := μ) (q := 0) (by rw [he, measure_empty])
  exact hh.trans (max_le le_rfl bot_le)

theorem roundColored_dist {x : FiniteMarked}
    {p₀ q₀ : RoundPlacement x false} {p₁ q₁ : RoundPlacement x true}
    {e : Bool → SphereClosureMap} {δ : ℝ}
    (h₀ : ∀ z : sourceClosedSide x false, dist (q₀.chart (e false) z) (p₀.chart (e false) z) < δ)
    (h₁ : ∀ z : sourceClosedSide x true, dist (q₁.chart (e true) z) (p₁.chart (e true) z) < δ)
    (z : Source x.1) : dist (roundColored q₀ q₁ e z) (roundColored p₀ p₁ e z) < δ := by
  unfold roundColored
  rw [dist_prod_same_right]
  unfold roundPatch
  split_ifs with hz
  · exact h₀ ⟨z, hz⟩
  · exact h₁ ⟨z, sourceClosedSide_other x hz⟩

theorem roundAreaDistance_approx {x : FiniteMarked}
    {p₀ q₀ : RoundPlacement x false} {p₁ q₁ : RoundPlacement x true}
    (r : CutRecord) {δ : ℝ} (hδ : 0 < δ)
    (h₀ : ∀ z : sourceClosedSide x false, dist (q₀.chart (r.2.2.1 false) z) (p₀.chart (r.2.2.1 false) z) < δ)
    (h₁ : ∀ z : sourceClosedSide x true, dist (q₁.chart (r.2.2.1 true) z) (p₁.chart (r.2.2.1 true) z) < δ) :
    roundAreaDistance q₀ q₁ r ≤ ENNReal.ofReal δ + roundAreaDistance p₀ p₁ r := by
  have hh := levyProkhorov_map_le_uniform
    (ST1.area (ST1.representative x.1.2.1).1.val)
    ((roundColored_measurable q₀ q₁).comp measurable_prodMk_left)
    ((roundColored_measurable p₀ p₁).comp measurable_prodMk_left)
    hδ (roundColored_dist h₀ h₁)
  exact (levyProkhorovEDist_triangle _ _ _).trans (add_le_add hh le_rfl)

theorem readableClosedSide_eq {r : CutRecord} (hr : RecordGood r) :
    readableClosedSide r = recordClosedSide r false := by
  exact (sideDomain_closure hr.central_simple hr.central_planar _).symm

theorem roundColored_eq {x : FiniteMarked}
    (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true)
    {r : CutRecord} (H₀ H₁ : Sphere ≃ₜ Sphere)
    (he₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₀ (OnePoint.some z) = closureExtension (r.2.2.1 false) z)
    (he₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₁ (OnePoint.some z) = closureExtension (r.2.2.1 true) z)
    (hS₀ : H₀ '' closedDisc = recordClosedSide r false) :
    roundColored p₀ p₁ r.2.2.1 = coloredSplit (recordClosedSide r false) (p₀.place.trans H₀) (p₁.place.trans H₁) := by
  funext z
  have hz := p₀.post_closed_iff H₀ hS₀ z
  unfold roundColored roundPatch coloredSplit splitMap areaColor
  by_cases hh : z ∈ sourceClosedSide x false
  · simp only [hh, hz, ↓reduceDIte, ↓reduceIte, p₀.chart_eq he₀]
    rfl
  · simp only [hh, hz, ↓reduceDIte, ↓reduceIte, p₁.chart_eq he₁]
    rfl

theorem roundAreaDistance_of_seamed {x : FiniteMarked} {r : CutRecord}
    (hr : RecordGood r) (p₀ : RoundPlacement x false) (p₁ : RoundPlacement x true)
    (H₀ H₁ : Sphere ≃ₜ Sphere)
    (he₀ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₀ (OnePoint.some z) = closureExtension (r.2.2.1 false) z)
    (he₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H₁ (OnePoint.some z) = closureExtension (r.2.2.1 true) z)
    (hS₀ : H₀ '' closedDisc = recordClosedSide r false)
    {ε : ℝ} (hε : 0 < ε)
    (h : Seamed ε x r (p₀.place.trans H₀) (p₁.place.trans H₁) (postTour H₀ p₀.tour) (postTour H₁ p₁.tour)) :
    roundAreaDistance p₀ p₁ r ≤ ENNReal.ofReal (2 * ε) := by
  unfold roundAreaDistance
  rw [roundColored_eq p₀ p₁ H₀ H₁ he₀ he₁ hS₀, readableClosedSide_eq hr]
  have hf := (p₀.place.trans H₀).continuous.measurable
  have hg := (p₁.place.trans H₁).continuous.measurable
  have hs : MeasurableSet (recordClosedSide r false) := isClosed_closure.measurableSet
  have hm := coloredSplit_measurable hs hf hg
  have hn := coloredTarget_measurable hs
  have : IsProbabilityMeasure ((ST1.area (ST1.representative x.1.2.1).1.val).map
      (coloredSplit (recordClosedSide r false) (p₀.place.trans H₀) (p₁.place.trans H₁))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((r.1.1.2 : Measure Sphere).map (coloredTarget (recordClosedSide r false))) :=
    (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).2 inferInstance
  apply levyProkhorov_le_of_closed (by positivity)
  apply coloredSplit_area hs isClosed_closure.measurableSet (recordClosedSide_cover hr)
    (by
      change (r.1.1.2 : Measure Sphere) (recordClosedSide r false ∩ recordClosedSide r true) = 0
      rw [recordClosedSide_inter hr]
      exact hr.central_null)
    hf hg (h.closed_same hr false) hε.le h.side₀.area h.side₁.area

#print axioms roundAreaDistance_of_seamed
#print axioms roundAreaDistance_approx
end CriticalFK.P495
