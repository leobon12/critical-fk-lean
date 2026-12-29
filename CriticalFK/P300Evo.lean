import InteractingSLE.Spec.Coupling.WholeField7Cover

/-!
# P300: the box count along an evolution at 4, exponent `15/8`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P300

open InteractingSLE InteractingSLE.Dimension QuantumZipper QuantumZipper.RS WangWu.TraceGlue

/-! ### The count along an evolution -/

section Evo

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- `ae_tendsto_dyadicCount_trace_four` with the bound `C (2^n)^(15/8)` itself in the conclusion. -/
theorem ae_exists_dyadicCount_trace_le [IsProbabilityMeasure P]
    (hE : IsIntegratedSLEEvolution 4 xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η → ∀ T : ℝ≥0, (T : ℝ≥0∞) < ζ ω →
      ∀ K : Set ℂ, IsCompact K → K ⊆ QuantumZipper.H →
        ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (dyadicCount n (η '' Icc 0 T ∩ K) : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ (15 / 8 : ℝ) := by
  have hloc := fun i : ℚ × ℚ × ℕ => Dimension.exists_brownian_localization four_pos hE
    ((i.1 : ℝ).toNNReal) ((i.2.1 : ℝ).toNNReal) (show (0 : ℝ) < 1 / ((i.2.2 : ℝ) + 1) by positivity)
  choose X hXm μ hμprob hμBM hac hXeq using hloc
  have hgood : ∀ i, ∀ᵐ ω ∂P, Continuous (drive 4 canonBM (X i ω)) ∧
      drive 4 canonBM (X i ω) 0 = 0 ∧
      IsSimpleRadialChain (drive 4 canonBM (X i ω)) := fun i => by
    have := hμprob i
    exact ae_of_ae_map (hXm i).aemeasurable ((hac i).ae_le (WangWu.ae_isSimpleRadialChain_drive_four (hμBM i)))
  have hdim : ∀ i, ∀ᵐ ω ∂P,
      HasInteriorDimBound (interiorDimBound 4) (drive 4 canonBM (X i ω)) := fun i => by
    have := hμprob i
    filter_upwards [ae_trace_good_of_absolutelyContinuous four_pos (by norm_num) (hXm i).aemeasurable
      (hμBM i) (hac i)] with ω h using h.2.2
  filter_upwards [ae_all_iff.2 hgood, ae_all_iff.2 hdim, ae_all_iff.2 hXeq, hE.ae_forall_ne_of_mem_H,
    hE.2.2.2.2] with ω hg hd hx hgap hp η hη T hT K hK hKH
  exact WholeField.exists_dyadicCount_trace_le hη hp.2.2.2.1 hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    (fun i => X i ω) hg hd (fun i t ht htζ hgp => hx i t ht htζ hgp) (hgap η hη) hT hK hKH

end Evo

end CriticalFK.P300
