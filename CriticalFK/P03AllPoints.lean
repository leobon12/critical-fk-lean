import CriticalFK.P03SmallWitness
import CriticalFK.P03AnnularTraces
import SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.AX3

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2
namespace CriticalFK.P03

/-- Small annuli are invariant under a positive finite metric normalization. -/
theorem selfSmallAnnuli_of_scale {D E : LSCMetric} {C : ℝ} (hC : 0 < C)
    (hscale : ∀ x y : ℂ, D (x, y) = ENNReal.ofReal C * E (x, y))
    (hsmall : PfeAxioms.SelfSmallAnnuli E univ) : PfeAxioms.SelfSmallAnnuli D univ := by
  have hc0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  intro z hz hns δ hδ ρ hρ
  have hnsE : PfeWeyl.IsNonsingular E z := by
    obtain ⟨w, hw, hwfin⟩ := hns
    refine ⟨w, hw, lt_top_iff_ne_top.mpr ?_⟩
    intro he
    rw [hscale, he, ENNReal.mul_top hc0] at hwfin
    exact (lt_irrefl _ hwfin)
  obtain ⟨A, hA1, hA2, hA3⟩ := hsmall z hz hnsE (δ / C) (div_pos hδ hC) ρ hρ
  refine ⟨A, hA1, hA2, ?_⟩
  rw [Uniqueness.Positivity.Witnesses.aroundDist_eq_mul_of_dist_scale
    E D (ENNReal.ofReal C) hc0 ENNReal.ofReal_ne_top hscale]
  calc ENNReal.ofReal C * aroundDist E A
      < ENNReal.ofReal C * ENNReal.ofReal (δ / C) := by
        gcongr
        exact ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne']

theorem ae_selfSmallAnnuli
    {ξ : Set.Ioi (0 : ℝ)} {D : LQGMetric.DistC → LSCMetric}
    (hQ : IsLFPPExponent ξ 2) (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : IsNormalizedWholePlaneGFF h P) :
    ∀ᵐ ω ∂P, PfeAxioms.SelfSmallAnnuli (D (h ω)) univ := by
  choose m hm using fun ε => (existsUnique_isLFPPNormalizer ξ ε).exists
  obtain ⟨E, hE, hsmall⟩ := exists_weak_small ξ 2 hQ m hm radius radius_tendsto
  obtain ⟨C, hC, hscale⟩ := weakLQGMetric_unique ξ 2 hQ D E
    (Strong.isWeakLQGMetric_of_isStrongLQGMetric hD) hE
  filter_upwards [hsmall P h hh,
    hscale P h (LQGMetric.GM.isGFFPlusCont_of_isWholePlaneGFF hh.1)] with ω hs hω
  exact selfSmallAnnuli_of_scale hC hω hs

theorem sampled_point_annuli
    {ξ : Set.Ioi (0 : ℝ)} {D : LQGMetric.DistC → LSCMetric}
    (hQ : IsLFPPExponent ξ 2) (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : IsNormalizedWholePlaneGFF h P) (Z : Ω → ℂ)
    (hZ : ∀ᵐ ω ∂P, PfeWeyl.IsNonsingular (D (h ω)) (Z ω)) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∀ ρ : ℝ, 0 < ρ →
      ∃ A : EuclideanAnnulus, dist (Z ω) A.center < A.innerRadius ∧
        A.outerRadius < ρ ∧ aroundDist (D (h ω)) A < ENNReal.ofReal δ := by
  filter_upwards [ae_selfSmallAnnuli hQ hD P h hh, hZ] with ω hs hz
  exact hs (Z ω) (mem_univ _) hz

end CriticalFK.P03
