import CriticalFK.P1331Nuisance

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1331
open I01
attribute [local instance] pathMetric

/-- Duration/endpoint tails for one unretained sweep.
Use P1297.nuisanceMass_lengths_sum in P1297Endpoints,
P562.nuisanceMass_total_lt_top, S12.L7_8_endpoints and S13.U7_4_gaussian.
Keep the endpoint factors inside the single nuisance normalizer; localize
the retained block parameters using blockPair_tight in P1331Retained.
Only three scalar coordinates occur here; no path or payload tightness. -/
def Gap1 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ i : Fin c.key.schema.sweeps,
    ¬ c.sweepRetained i.val → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop,
        completedReferenceLaw c (p.scale j) {k | A < sweepSize c (p.scale j) i k} ≤ ε

/-- Interior bridge compact containment.
Disintegrate by exact lengths and endpoints using P1297Endpoints, then use
S12.L7_8_bridges only on the indicated positive-duration compact sets.
Convert its unit-time paths to physical time; use P574.tight_of_tendsto and
path_tight in P1331Outline. The conditional bridge estimates are uniform
over the compact parameter set, so this estimate needs no scalar-tail gap. -/
def Gap2 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ i : Fin c.key.schema.sweeps,
    ¬ c.sweepRetained i.val → ∀ a A : ℝ, 0 < a → 0 < A →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set S12.SidePath, IsCompact K ∧
        ∀ᶠ j in atTop, completedReferenceLaw c (p.scale j)
          {k | a ≤ sweepTime c (p.scale j) i k ∧
            sweepSize c (p.scale j) i k ≤ A ∧ sweepPath c (p.scale j) i k ∉ K} ≤ ε

/-- Short-duration excursion estimate.
Use exact conditioning from P1297Endpoints and the tail/truncated-moment
bounds in S08.L5_10e (S08StatementsCauchy), with the geometric run estimates
S12.U7_7a_exact and U7_7a_tilt (S12StatementsBridges) where needed.
Control the normalized joint weight, including zero-length/fallback cases.
Turn spatial bounds into convergence to zeroPath in the original local J1
topology; sweepDistance uses a compatible metric. Do not apply
S12.L7_8_bridges at duration zero. No compactness or other gap is assumed. -/
def Gap3 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ i : Fin c.key.schema.sweeps,
    ¬ c.sweepRetained i.val → ∀ A : ℝ, 0 < A →
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop,
          completedReferenceLaw c (p.scale j)
            {k | sweepTime c (p.scale j) i k < a ∧
              sweepSize c (p.scale j) i k ≤ A ∧ δ < sweepDistance c (p.scale j) i k} ≤ ε

/-- The three estimates imply the requested path compact containment;
retained coordinates and coordinates beyond the finite schema are proved. -/
theorem Gap2_plan (hB : BlockReadoutBorel) (h₁ : Gap1) (h₂ : Gap2) (h₃ : Gap3) :
    P1297.Gap2 := by
  apply Gap2_outline
  intro Ω _ p F L hex c hc i
  by_cases hir : c.sweepRetained i
  · exact retained_tight hB Ω p F L hex c hc i hir
  by_cases hi : i < c.key.schema.sweeps
  swap
  · exact outside_tight hB Ω p F L hex c hc i (by omega)
  let μ : ℕ → Measure S12.SidePath := fun j => coordinateLaw c (p.scale j) (F j c) i
  apply tight_of_ball_compact μ zeroPath
    (fun j => coordinate_singleton hB c _ _ (hex.2.1.1 j c) i)
  intro ε hε δ hδ
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < (ε / 2) / 2 := ENNReal.half_pos hε2.ne'
  obtain ⟨A, hA, ht⟩ := h₁ Ω p F L hex c hc ⟨i, hi⟩ hir _ hε2
  obtain ⟨a, ha, hz⟩ := h₃ Ω p F L hex c hc ⟨i, hi⟩ hir A hA _ hε4 δ hδ
  obtain ⟨K, hK, hm⟩ := h₂ Ω p F L hex c hc ⟨i, hi⟩ hir a A ha hA _ hε4
  refine ⟨K, hK, ?_⟩
  filter_upwards [ht, hz, hm] with j hjt hjz hjm
  change coordinateLaw c (p.scale j) (F j c) i _ ≤ ε
  rw [coordinateLaw_eq_raw hB c _ _ (hex.2.1.1 j c),
    Measure.map_apply (measurable_of_countable _)
      (Metric.isClosed_closedBall.union hK.isClosed).measurableSet.compl]
  have hs : (fun k : RawChartKey c => stepWordPath (p.scale j) (keyWord c k i)) ⁻¹'
      (Metric.closedBall zeroPath δ ∪ K)ᶜ ⊆
      {k | A < sweepSize c (p.scale j) i k} ∪
        ({k | a ≤ sweepTime c (p.scale j) i k ∧
          sweepSize c (p.scale j) i k ≤ A ∧ sweepPath c (p.scale j) i k ∉ K} ∪
        {k | sweepTime c (p.scale j) i k < a ∧
          sweepSize c (p.scale j) i k ≤ A ∧ δ < sweepDistance c (p.scale j) i k}) := by
    intro k hk
    change ¬ (dist (sweepPath c (p.scale j) i k) zeroPath ≤ δ ∨
      sweepPath c (p.scale j) i k ∈ K) at hk
    rw [not_or] at hk
    by_cases hb : A < sweepSize c (p.scale j) i k
    · exact Or.inl hb
    · right
      by_cases hd : a ≤ sweepTime c (p.scale j) i k
      · exact Or.inl ⟨hd, le_of_not_gt hb, hk.2⟩
      · exact Or.inr ⟨lt_of_not_ge hd, le_of_not_gt hb, lt_of_not_ge hk.1⟩
  refine (measure_mono hs).trans ((measure_union_le _ _).trans
    ((add_le_add hjt ((measure_union_le _ _).trans (add_le_add hjm hjz))).trans ?_))
  rw [ENNReal.add_halves, ENNReal.add_halves]

end CriticalFK.P1331
