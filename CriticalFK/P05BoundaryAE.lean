import CriticalFK.P05BoundaryUnion
import CriticalFK.P05BoundaryGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open LQGMetric DFGPS SupTail
namespace CriticalFK.P05.Boundary

lemma tendsto_ceiling_bound (D M : ℝ) :
    Tendsto (fun b : ℝ => ENNReal.ofReal
      (D * (b + M + 1) * Real.exp ((3 - slope) * (b + M + 1) - 3 * (b - M))))
      atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 slope slope_pos
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 slope slope_pos
  simp only [Real.rpow_one] at h1
  simp only [Real.rpow_zero, one_mul] at h0
  have ht : Tendsto (fun b : ℝ => (D * Real.exp ((3 - slope) * (M + 1) + 3 * M)) *
      (b * Real.exp (-slope * b) + (M + 1) * Real.exp (-slope * b))) atTop
      (𝓝 ((D * Real.exp ((3 - slope) * (M + 1) + 3 * M)) * (0 + (M + 1) * 0))) :=
    tendsto_const_nhds.mul (h1.add (tendsto_const_nhds.mul h0))
  have ht' : Tendsto (fun b : ℝ => D * (b + M + 1) *
      Real.exp ((3 - slope) * (b + M + 1) - 3 * (b - M))) atTop (𝓝 0) := by
    convert (ht : Tendsto (fun b : ℝ => (D * Real.exp ((3 - slope) * (M + 1) + 3 * M)) *
      (b * Real.exp (-slope * b) + (M + 1) * Real.exp (-slope * b))) atTop
      (𝓝 ((D * Real.exp ((3 - slope) * (M + 1) + 3 * M)) * (0 + (M + 1) * 0)))) using 1
    · funext b
      rw [show (3 - slope) * (b + M + 1) - 3 * (b - M) = ((3 - slope) * (M + 1) + 3 * M) + (-slope * b) by ring,
        Real.exp_add]
      ring
    · simp
  simpa using ENNReal.tendsto_ofReal ht'

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- A uniform first-crossing estimate gives an almost surely finite ceiling. -/
theorem ceiling_ae_of_nets (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z))
    {K : Set ℂ} (hK : IsCompact K)
    (m : ℕ → ℕ) (w : ∀ n, Fin (m n) → ℂ)
    (hw : ∀ n i, w n i ∈ K)
    (hnet : ∀ n x, x ∈ K → ∃ i, ‖x - w n i‖ ≤ ceilingRadius n)
    {A : ℝ} (hA : 0 ≤ A)
    (hcard : ∀ n, (m n : ℝ) ≤ A * (ceilingRadius n)⁻¹) :
    ∀ᵐ ω ∂P, ∃ b : ℝ, ∀ t ≥ (0 : ℝ), ∀ x ∈ K,
      H (Real.exp (-t)) x ω ≤ slope * t + b := by
  obtain ⟨D, hD, htail⟩ := ceiling_union_tail hh hH hm m w hA hcard
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂P, ω ∈ ceilingInitial H K M →
      ∃ b : ℝ, ∀ t ≥ (0 : ℝ), ∀ x ∈ K, H (Real.exp (-t)) x ω ≤ slope * t + b := by
    intro M
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (tendsto_ceiling_bound D M)
    filter_upwards [eventually_ge_atTop (M : ℝ)] with b hb
    apply (measure_mono (show {ω | ¬ (ω ∈ ceilingInitial H K M →
        ∃ b : ℝ, ∀ t ≥ (0 : ℝ), ∀ x ∈ K,
          H (Real.exp (-t)) x ω ≤ slope * t + b)} ⊆
        ceilingInitial H K M ∩ ceilingBad H K b from ?_)).trans
    · exact (measure_mono (ceiling_bad_subset_cell_union hH K m w hw hnet hb)).trans
        (htail (b + M + 1) (by have := Nat.cast_nonneg (α := ℝ) M; linarith) (b - M))
    · intro ω hω
      simp only [not_imp] at hω
      refine ⟨hω.1, ?_⟩
      have hn := hω.2
      push_neg at hn
      exact hn b
  filter_upwards [ae_all_iff.2 hM] with ω hω
  obtain ⟨M, hM⟩ := ceilingInitial_exhausts hH hK ω
  exact hω M hM

/-- Whole-plane circle averages on any fixed real segment have an almost sure ceiling. -/
theorem whole_plane_segment_ceiling (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z))
    (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂P, ∃ b : ℝ, ∀ t ≥ (0 : ℝ), ∀ x ∈ lineSegment a R,
      H (Real.exp (-t)) x ω ≤ slope * t + b := by
  classical
  choose m w hcard hw hnet using fun n =>
    segment_internal_net a hR (ceilingRadius_pos n) (ceilingRadius_le_one n)
  exact ceiling_ae_of_nets hh hH hm (isCompact_lineSegment a R) m w hw hnet
    (by positivity) hcard

end CriticalFK.P05.Boundary
