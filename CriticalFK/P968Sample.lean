import CriticalFK.P968Space
import CriticalFK.P968Limit
import CriticalFK.P968Lift
import CriticalFK.P551Finite
import CriticalFK.P551Extraction
import CriticalFK.P505

/-! The random elements of one chart and one rank list, set to a constant off their event,
and their stable limits along one subsequence. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical unitInterval BoundedContinuousFunction
namespace CriticalFK.P968
open I01

section
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)

/-- The event of a finite chart at one rank list. -/
def listEvent (c : FiniteChartCode) (l : List ℕ) (j : ℕ) : Set (Ω × Seeds) :=
  withList l ⁻¹' finiteChartEvent p c l.sum j

theorem listEvent_eq (c : FiniteChartCode) {l : List ℕ} {bound : ℕ} (hl : ∀ i ∈ l, i ≤ bound)
    (j : ℕ) : withList l ⁻¹' finiteChartEvent p c bound j = listEvent p c l j := by
  ext y
  simp only [listEvent, finiteChartEvent, boundedChartMarks, withList, mem_preimage, mem_ofPred_eq]
  have h1 : ∀ i ∈ l, i ≤ l.sum := fun i hi => List.le_sum_of_mem hi
  constructor
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨⟨a, h1⟩, b⟩
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨⟨a, hl⟩, b⟩

def eventVersion (c : FiniteChartCode) (l : List ℕ) (j : ℕ) : Set (Ω × Seeds) :=
  toMeasurable (p.law.prod seedsLaw) (listEvent p c l j)

/-- The joint reading on its event, a constant elsewhere. -/
def localJoint (i : FiniteChartCode × List ℕ) (j : ℕ) (y : Ω × Seeds) : BlockJoint i.1 :=
  if y ∈ eventVersion p i.1 i.2 j then finiteJointAt p F i.1 j (withList i.2 y)
  else Classical.arbitrary _

variable {p F}

theorem listEvent_null (hmark : I01.ChartMarkingFinite) (hp : IsMarkedPrimaryExtraction p)
    (c : FiniteChartCode) (l : List ℕ) (j : ℕ) :
    NullMeasurableSet (listEvent p c l j) (p.law.prod seedsLaw) := by
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  exact (hmark Ω p hp c l.sum j).1.preimage (withList_quasi p.law l)

theorem joint_measurable (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel)
    (hp : IsMarkedPrimaryExtraction p) (hF : F.Borel) (c : FiniteChartCode) (j : ℕ) :
    Measurable (finiteJointAt p F c j) :=
  P551.finiteJointAt_measurable P505.FiniteFanRealization_of hread hcut p hp F hF c j

theorem localJoint_measurable (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel)
    (hp : IsMarkedPrimaryExtraction p) (hF : F.Borel) (i : FiniteChartCode × List ℕ) (j : ℕ) :
    Measurable (localJoint p F i j) :=
  Measurable.ite (measurableSet_toMeasurable _ _)
    ((joint_measurable hread hcut hp hF i.1 j).comp (withList_measurable i.2)) measurable_const

theorem localJoint_tight (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel)
    (hmark : I01.ChartMarkingFinite) (ht : P551.ActualTight)
    (hp : IsMarkedPrimaryExtraction p) (hF : F.Borel) (i : FiniteChartCode × List ℕ) :
    IsTightMeasureSet (range fun j => (p.law.prod seedsLaw).map (localJoint p F i j)) := by
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  obtain ⟨c, l⟩ := i
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hb⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (ht Ω p F hF hp c l.sum)) ε hε
  refine ⟨insert (Classical.arbitrary (BlockJoint c)) K, hK.insert _, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hKm := hK.isClosed.measurableSet
  have hJ := joint_measurable hread hcut hp hF c j
  refine le_trans ?_ (hb _ ⟨j, rfl⟩)
  change (p.law.prod seedsLaw).map (localJoint p F (c, l) j) _ ≤
    ((p.law.prod mosaicMarkLaw).restrict (finiteChartEvent p c l.sum j)).map
      (finiteJointAt p F c j) Kᶜ
  rw [Measure.map_apply (localJoint_measurable hread hcut hp hF (c, l) j)
    (hK.insert _).isClosed.measurableSet.compl, Measure.map_apply hJ hKm.compl,
    Measure.restrict_apply (hJ hKm.compl)]
  have hsub : localJoint p F (c, l) j ⁻¹' (insert (Classical.arbitrary (BlockJoint c)) K)ᶜ ⊆
      eventVersion p c l j ∩ withList l ⁻¹' (finiteJointAt p F c j ⁻¹' Kᶜ) := by
    intro y hy
    by_cases h : y ∈ eventVersion p c l j
    · refine ⟨h, fun hk => hy (Or.inr ?_)⟩
      simpa only [localJoint, h, ite_true] using hk
    · exact absurd (Or.inl (by simp only [localJoint, h, ite_false])) hy
  refine (measure_mono hsub).trans ?_
  have hn := listEvent_null hmark hp c l j
  have hae : (eventVersion p c l j ∩ withList l ⁻¹' (finiteJointAt p F c j ⁻¹' Kᶜ) : Set _)
      =ᵐ[p.law.prod seedsLaw] (listEvent p c l j ∩ withList l ⁻¹' (finiteJointAt p F c j ⁻¹' Kᶜ) :
        Set _) := hn.toMeasurable_ae_eq.inter (ae_eq_refl _)
  rw [measure_congr hae, inter_comm (finiteJointAt p F c j ⁻¹' Kᶜ)]
  have hS : NullMeasurableSet (finiteChartEvent p c l.sum j ∩ finiteJointAt p F c j ⁻¹' Kᶜ)
      (p.law.prod mosaicMarkLaw) := (hmark Ω p hp c l.sum j).1.inter (hJ hKm.compl).nullMeasurableSet
  have hle : (p.law.prod seedsLaw).map (withList l) ≤ p.law.prod mosaicMarkLaw := by
    rw [withList_law]; exact Measure.restrict_le_self
  calc (p.law.prod seedsLaw) (withList l ⁻¹' (finiteChartEvent p c l.sum j ∩
        finiteJointAt p F c j ⁻¹' Kᶜ))
      = (p.law.prod seedsLaw).map (withList l) (finiteChartEvent p c l.sum j ∩
        finiteJointAt p F c j ⁻¹' Kᶜ) :=
        (Measure.map_apply₀ (withList_measurable l).aemeasurable
          (hS.mono_ac hle.absolutelyContinuous)).symm
    _ ≤ _ := hle _

/-- One subsequence and one kernel for every chart and every rank list. -/
theorem local_limits (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel)
    (hmark : I01.ChartMarkingFinite) (ht : P551.ActualTight)
    (hp : IsMarkedPrimaryExtraction p) (hF : F.Borel) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ i : FiniteChartCode × List ℕ,
      ∃ K : (Ω × Seeds) × I → BlockJoint i.1, Measurable K ∧
        StableTo (p.law.prod seedsLaw) (fun j => localJoint p F i (r j)) K := by
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  exact stable_diagonal (fun i => localJoint p F i) (localJoint_measurable hread hcut hp hF)
    (localJoint_tight hread hcut hmark ht hp hF)

end
end CriticalFK.P968
