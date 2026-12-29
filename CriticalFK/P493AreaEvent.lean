import CriticalFK.P493Measure
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Thickening

/-! The exact closed-set area inequalities form a Borel relation. -/
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P493

variable {Z X : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
  [OpensMeasurableSpace Z] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem isClosed_mem_closeds : IsClosed {p : X × Closeds X | p.1 ∈ p.2} := by
  have he : {p : X × Closeds X | p.1 ∈ p.2} =
      {p : X × Closeds X | Metric.infEDist p.1 p.2 = 0} := by
    ext p
    exact Metric.mem_iff_infEDist_zero_of_closed p.2.isClosed
  rw [he]
  exact isClosed_eq (Closeds.continuous_infEDist (α := X)) continuous_const

theorem isOpen_mem_thickening_closeds (ε : ℝ) :
    IsOpen {p : X × Closeds X | p.1 ∈ Metric.thickening ε (p.2 : Set X)} := by
  simpa only [Metric.mem_thickening_iff_infEDist_lt] using
    isOpen_lt (Closeds.continuous_infEDist (α := X)) continuous_const

theorem finite_area_le_iff (μ ν : FiniteMeasure X) (A B : Set X)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (μ : Measure X) A ≤ (ν : Measure X) B + ENNReal.ofReal ε ↔
      (μ A : ℝ) ≤ (ν B : ℝ) + ε := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)]
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε]
  rfl

/-- The quantifier over all closed tests does not cost universal measurability:
the hyperspace of closed tests is compact, and violations have closed levels. -/
theorem measurableSet_area_bound (μ ν : Z → FiniteMeasure X)
    (hμ : Continuous μ) (hν : Continuous ν) (R : Z → Closeds X)
    (hR : Continuous R) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasurableSet {z | ∀ S : Set X, IsClosed S →
      (μ z : Measure X) (S \ Metric.thickening ε (R z : Set X)) ≤
        (ν z : Measure X) (Metric.thickening ε S) + ENNReal.ofReal ε} := by
  let E : Set ((Z × Closeds X) × X) :=
    {p | p.2 ∈ p.1.2 ∧ p.2 ∉ Metric.thickening ε (R p.1.1 : Set X)}
  have hE : IsClosed E :=
    (isClosed_mem_closeds.preimage (continuous_snd.prodMk continuous_fst.snd)).inter
      ((isOpen_mem_thickening_closeds ε).preimage
        (continuous_snd.prodMk (hR.comp continuous_fst.fst))).isClosed_compl
  have hl := upperSemicontinuous_closed_mass_real (fun p : Z × Closeds X => μ p.1)
    (hμ.comp continuous_fst) hE
  let G : Set ((Z × Closeds X) × X) :=
    {p | p.2 ∈ Metric.thickening ε (p.1.2 : Set X)}
  have hG : IsOpen G := (isOpen_mem_thickening_closeds ε).preimage
    (continuous_snd.prodMk continuous_fst.snd)
  have hr := lowerSemicontinuous_open_mass_real (fun p : Z × Closeds X => ν p.1)
    (hν.comp continuous_fst) hG
  have hm := measurableSet_forall_compact_le hl (hr.add continuous_const.lowerSemicontinuous)
      (g := fun p => (ν p.1 {x | (p, x) ∈ G} : ℝ) + ε)
  convert hm using 1
  ext z
  change (∀ S : Set X, IsClosed S → _) ↔ ∀ K : Closeds X, _
  constructor
  · intro h K
    exact (finite_area_le_iff _ _ _ _ hε).mp (h K K.isClosed)
  · intro h S hS
    exact (finite_area_le_iff _ _ _ _ hε).mpr (h ⟨S, hS⟩)

#print axioms measurableSet_area_bound
end CriticalFK.P493
