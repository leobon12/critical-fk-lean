import CriticalFK.P1404Law
import CriticalFK.P2243Slice

/-! P1404 for the tapes which show the head of the central ring: on the good charts the raw key and the private tapes are independent, exactly. For fixed marks this is
`P2243.shownSlice_of`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1404
open I01 P562 P564

/-- For fixed marks. -/
theorem slice {c : FiniteChartCode} (hc : c.Separable) (hs : Stable c) {P : ℝ} (hP : 0 < P) (m : MosaicMarks) (K : Set (RawChartKey c))
    {S : Set (Fin c.blocks → BlockSeeds)} (hS : MeasurableSet S) :
    pairLaw P {x | (Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ tapes c P (x,m) ∈ S} =
      pairLaw P {x | Good c P x m ∧ rawChartKey c x P m ∈ K} * (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S :=
  P2243.shownSlice_of c hc hs P hP m K S hS

/-- For the marked map and the marks together, on any set of marks. -/
theorem rect {c : FiniteChartCode} (hc : c.Separable) (hs : Stable c) {P : ℝ} (hP : 0 < P) {B : Set MosaicMarks} (hB : MeasurableSet B)
    (K : Set (RawChartKey c)) {S : Set (Fin c.blocks → BlockSeeds)} (hS : MeasurableSet S) :
    ((pairLaw P).prod mosaicMarkLaw) {z | (z.2 ∈ B ∧ Good c P z.1 z.2 ∧ rawChartKey c z.1 P z.2 ∈ K) ∧ tapes c P z ∈ S} =
      ((pairLaw P).prod mosaicMarkLaw) {z | z.2 ∈ B ∧ Good c P z.1 z.2 ∧ rawChartKey c z.1 P z.2 ∈ K} *
        (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S :=
  rect_of hP (tapes_measurable c P) hB K hS fun m => slice hc hs hP m K hS

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound j : ℕ}

/-- On the good charts the raw key and the private tapes are independent. -/
theorem good_law (hc : c.Separable) (hs : Stable c) (hP : 0 < p.scale j) (hf : Measurable (p.finite j))
    (hl : p.law.map (p.finite j) = pairLaw (p.scale j)) [IsProbabilityMeasure p.law] :
    ((finiteChartMeasure p c bound j).restrict (goodSet p c j)).map (fun z => (finiteKey p c j z, blockTapes p c j z)) =
      (((finiteChartMeasure p c bound j).restrict (goodSet p c j)).map (finiteKey p c j)).prod
        (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : IsProbabilityMeasure blockSeedsLaw := by unfold blockSeedsLaw; infer_instance
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have : IsFiniteMeasure (finiteChartMeasure p c bound j) := chart_finite
  have hk : Measurable (finiteKey p c j) := finiteKey_measurable hf
  have ht : Measurable (blockTapes p c j) := blockTapes_measurable hf c
  have hB : MeasurableSet {m : MosaicMarks | boundedChartMarks c bound m} :=
    measurableSet_setOfPred.2 (P1115.bounded_measurable c bound)
  have hφ : Measurable (Prod.map (p.finite j) id : Ω × MosaicMarks → PalmSample × MosaicMarks) := hf.prodMap measurable_id
  have hlaw : (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) = (pairLaw (p.scale j)).prod mosaicMarkLaw := by
    rw [← hl, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  symm
  apply Measure.prod_eq
  intro K S hK hS
  rw [Measure.map_apply (hk.prodMk ht) (hK.prod hS), Measure.map_apply hk hK,
    Measure.restrict_apply ((hk.prodMk ht) (hK.prod hS)), Measure.restrict_apply (hk hK), finiteChartMeasure,
    Measure.restrict_apply (((hk.prodMk ht) (hK.prod hS)).inter (goodSet_measurable hf)),
    Measure.restrict_apply ((hk hK).inter (goodSet_measurable hf))]
  have hT : Measurable (tapes c (p.scale j)) := tapes_measurable c (p.scale j)
  have h := rect hc hs hP hB K hS
  have m1 : MeasurableSet {z : PalmSample × MosaicMarks | z.2 ∈ {m | boundedChartMarks c bound m} ∧
      Good c (p.scale j) z.1 z.2 ∧ rawChartKey c z.1 (p.scale j) z.2 ∈ K} :=
    (measurable_snd hB).inter ((measurableSet_setOfPred.2 (good_measurable c _)).inter ((rawChartKey_measurable c _) hK))
  have m2 : MeasurableSet {z : PalmSample × MosaicMarks | (z.2 ∈ {m | boundedChartMarks c bound m} ∧
      Good c (p.scale j) z.1 z.2 ∧ rawChartKey c z.1 (p.scale j) z.2 ∈ K) ∧ tapes c (p.scale j) z ∈ S} := m1.inter (hT hS)
  rw [← hlaw, Measure.map_apply hφ m1, Measure.map_apply hφ m2] at h
  convert h using 2
  · ext z
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h4.1, h3, h1⟩, h2⟩
    · rintro ⟨⟨h4, h3, h1⟩, h2⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4, h3.1⟩
  · congr 1
    ext z
    constructor
    · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨h4.1, h3, h1⟩
    · rintro ⟨h4, h3, h1⟩; exact ⟨⟨h1, h3⟩, h4, h3.1⟩

end

end CriticalFK.P1404
