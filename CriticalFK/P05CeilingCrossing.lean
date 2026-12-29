import CriticalFK.P05FirstCrossing
import CriticalFK.P05CeilingScale

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open LQGMetric DFGPS
namespace CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

def ceilingInitial (H : ℝ → ℂ → Ω → ℝ) (K : Set ℂ) (M : ℝ) : Set Ω :=
  {ω | ∀ t ∈ Icc (0 : ℝ) (3 * Real.log 2), ∀ x ∈ K,
    |H (Real.exp (-t)) x ω| ≤ M}

def ceilingBad (H : ℝ → ℂ → Ω → ℝ) (K : Set ℂ) (b : ℝ) : Set Ω :=
  {ω | ∃ t ≥ (0 : ℝ), ∃ x ∈ K, 2 * t + b < H (Real.exp (-t)) x ω}

def ceilingCell (H : ℝ → ℂ → Ω → ℝ) (n : ℕ) (w : ℂ) (L a : ℝ) : Set Ω :=
  {ω | (∀ u ≤ ceilingTime n,
      H (Real.exp (-(u : ℝ))) w ω - H 1 w ω < L + 2 * u) ∧
    a ≤ H (4 * ceilingRadius n) w ω - H 1 w ω +
      blockSup H (ceilingRadius n) w 1 ω - 2 * ceilingTime n}

lemma ceiling_bad_subset_cell_union (hH : IsCircleAvgVersion h P H)
    (K : Set ℂ) (m : ℕ → ℕ) (w : ∀ n, Fin (m n) × Fin (m n) → ℂ)
    (hw : ∀ n i, w n i ∈ K)
    (hnet : ∀ n x, x ∈ K → ∃ i, ‖x - w n i‖ ≤ ceilingRadius n)
    {M b : ℝ} (hb : M ≤ b) :
    ceilingInitial H K M ∩ ceilingBad H K b ⊆
      ⋃ n, ⋃ i, ceilingCell H n (w n i) (b + M + 1) (b - M) := by
  intro ω hω
  obtain ⟨n, t, ht, x, hx, htx, hpast⟩ := first_crossing_block
    (fun t x => H (Real.exp (-t)) x ω) K (Real.log_pos (by norm_num)) hb
    (fun t ht x hx => (le_abs_self _).trans (hω.1 t ht x hx)) hω.2
  obtain ⟨i, hi⟩ := hnet n x hx
  have hbase : |H 1 (w n i) ω| ≤ M := by
    simpa using hω.1 0 ⟨le_rfl, by positivity⟩ (w n i) (hw n i)
  have hbase' := abs_le.1 hbase
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, ?_⟩⟩
  constructor
  · intro u hu
    have hp := hpast u ⟨u.2, hu⟩ (w n i) (hw n i)
    linarith
  · have ho := circleBlock_dominates hH (ceilingRadius_pos n)
      (ceilingRadius_interval ht) hi ω
    have htime : (ceilingTime n : ℝ) ≤ t := by
      change ((n : ℝ) + 1) * Real.log 2 ≤ t
      nlinarith [ht.1, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    change b - M ≤ _
    linarith

/-- The continuous field is bounded on the initial compact space-time block. -/
lemma ceilingInitial_exhausts (hH : IsCircleAvgVersion h P H)
    {K : Set ℂ} (hK : IsCompact K) (ω : Ω) :
    ∃ M : ℕ, ω ∈ ceilingInitial H K M := by
  have hc : ContinuousOn (fun p : ℝ × ℂ => |H (Real.exp (-p.1)) p.2 ω|)
      (Icc (0 : ℝ) (3 * Real.log 2) ×ˢ K) := by
    apply ContinuousOn.abs
    exact (hH.cont ω).comp
      (by fun_prop : ContinuousOn (fun p : ℝ × ℂ => (Real.exp (-p.1), p.2)) _)
      (fun p hp => ⟨Real.exp_pos _, mem_univ _⟩)
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn hc).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_ge B
  refine ⟨M, fun t ht x hx => (hB ?_).trans hM⟩
  exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩

end CriticalFK.P05
