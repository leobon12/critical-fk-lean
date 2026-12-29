import CriticalFK.P191Comparison
import CriticalFK.P191MassLimit
import CriticalFK.P191Regular
import CriticalFK.P191Standard
import CriticalFK.P192Push
import CriticalFK.P190Transfer
import CriticalFK.P190Countable

/-! Assembly of the marked comparison from the realization of the recursive exploration, and of
P5.18. The realization `WindowRealization` is NOT proved here: it is the only hypothesis which is
not a named statement of the skeleton. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open S09

/-- The realization for every window whose ends are charged by no loop. -/
def Realization : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    sphereMarkedLaw {y | intrinsicLength y.1.1.1 y.2.1 = a ∨
      intrinsicLength y.1.1.1 y.2.1 = b} = 0 → WindowRealization a b

theorem marked_ae (h1 : CriticalFK.S08.P5_9) (h2 : CriticalFK.S02.CLE4SphereLaw) (a b : ℝ) :
    ∀ᵐ y ∂normalizedFinite (sphereWindowLaw a b), ∀ i : ST3.Occurrence y.1.1.2,
      ST3.occurrenceLoop i = y.2.1 → RegularLoop y := by
  have h : ∀ᵐ y ∂sphereWindowLaw a b, ∀ i : ST3.Occurrence y.1.1.2,
      ST3.occurrenceLoop i = y.2.1 → RegularLoop y := ae_restrict_of_ae (regular_ae h1 h2)
  exact Measure.ae_smul_measure h _

/-- **The marked comparison from the realization.** Masses by the exact ring identity and the
intensity of P3.1; geometry by P5.16, P5.17 and the side areas. -/
theorem comparison_of_realization (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.E3_1b)
    (h3 : CriticalFK.S08.P5_9) (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    (h5 : CriticalFK.S08.U5_9_measurable) (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.S09.U5_16b) (h8 : CriticalFK.S09.P5_16) (hreal : Realization) :
    CriticalFK.S09.FixedSizeMarkedComparison := by
  intro a b ha hab hend
  refine ⟨windowMass_tendsto h1 h2 h3 h4 h5 ha hab, fun _ r hr => ?_⟩
  obtain ⟨s, hs, Ω, _, _, Q, X, Y, hQ, hX, hY, e1, e2, h⟩ := hreal a b ha hab hend r hr
  have := coupling_eq
  have hm : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  refine ⟨s, hs, Q.map fun ω => (X ω, Y ω), (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hQ,
    fun j => ?_, ?_, ?_⟩
  · have hj : Measurable (fun x : (ℕ → FiniteMarked) × SphereMarked => x.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    exact (Measure.map_map hj hm).trans (e1 j)
  · exact (Measure.map_map measurable_snd hm).trans e2
  · refine P192.ae_map_push hm ?_
    have h9 := ae_of_ae_map hY.aemeasurable (e2 ▸ marked_ae h3 h6 a b)
    filter_upwards [h, h9] with ω hω hr
    have hω' := hω
    obtain ⟨p, -, -, -, ⟨q, -, i, hi, -⟩, -⟩ := hω'
    exact comparison_of_presentation h7 h8 (hr i hi) hω

/-- P5.18 from the marked comparison: the two transfer clauses are theorems. -/
theorem P5_18_of (h1 : CriticalFK.S09.U5_18b) (h2 : CriticalFK.S09.FixedSizeMarkedComparison) :
    CriticalFK.S09.P5_18 :=
  ⟨P190.ExactVolumeKernelTransfer_of h1.2.1, h2, P190.CountableObservationTransfer_of⟩

#print axioms comparison_of_realization
#print axioms P5_18_of
end CriticalFK.P191
