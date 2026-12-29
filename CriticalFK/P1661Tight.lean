import CriticalFK.P1661Complete
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! P1661: relative compactness from subsequences, and Prokhorov's converse for laws of J1 paths. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P1661
open GMCTilings

theorem compact_closure {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] {F : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ F) → ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    IsCompact (closure F) := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  apply IsSeqCompact.isCompact
  intro u hu
  have hp : ∀ n : ℕ, (0:ℝ) < 1/((n:ℝ)+1) := fun n => by positivity
  choose s hsF hs using fun n => Metric.mem_closure_iff.1 (hu n) _ (hp n)
  obtain ⟨x, φ, hφ, hx⟩ := h s hsF
  have h0 : Tendsto (fun n => dist (u (φ n)) (s (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hs (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hx' : Tendsto (u ∘ φ) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
    have h1 := h0.add hx
    rw [add_zero] at h1
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (s (φ n)) _) h1
  exact ⟨x, isClosed_closure.mem_of_tendsto hx' (.of_forall fun n => hu _), φ, hφ, hx'⟩

/-- A relatively compact set of laws of J1 paths is tight. -/
theorem tight_of_compact {d : ℕ} {F : Set (ProbabilityMeasure (CadlagPath d))} (hF : IsCompact (closure F))
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ S : Set (CadlagPath d), IsCompact S ∧ ∀ μ ∈ F, (μ : Measure (CadlagPath d)) Sᶜ ≤ η := by
  let _ : PseudoMetricSpace (CadlagPath d) := PseudoEMetricSpace.toPseudoMetricSpace fun x y =>
    ((CadlagPath.edist_le_one x y).trans_lt ENNReal.one_lt_top).ne
  have : CompleteSpace (CadlagPath d) := complete
  obtain ⟨S, hS, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_of_isCompact_closure hF) η hη
  exact ⟨S, hS, fun μ hμ => h _ ⟨μ, hμ, rfl⟩⟩

end CriticalFK.P1661
#print axioms CriticalFK.P1661.tight_of_compact
