import CriticalFK.P03AnnularLoops
import LQGMetric.Field.CircleAvgRate

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric (DistC IsWholePlaneGFF addConst circleAvg)
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2
namespace CriticalFK.P03

/-- Normalization can be random and dependent on the field. -/
theorem whole_plane_small_annuli
    {ξ : Set.Ioi (0 : ℝ)} {D : DistC → LSCMetric}
    (hQ : IsLFPPExponent ξ 2) (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsWholePlaneGFF h P) :
    ∀ᵐ ω ∂P, PfeAxioms.SelfSmallAnnuli (D (h ω)) univ := by
  let c : Ω → ℝ := fun ω => circleAvg (h ω) 1 0
  let g : Ω → DistC := fun ω => addConst (h ω) (-c ω)
  have hc : Measurable c := (LQGMetric.measurable_circleAvg_left 1 0).comp hh.measurable
  have hg : IsNormalizedWholePlaneGFF g P := by
    apply isNormalizedWholePlaneGFF_iff_old.2
    refine ⟨hh.addConst hc.neg, ?_⟩
    filter_upwards [LQGMetric.CircleAvg.ae_circleAvg_addConst_one_zero hh] with ω hω
    dsimp [g, c]
    rw [hω, add_neg_cancel]
  have hinv (ω : Ω) : addConst (g ω) (c ω) = h ω := by
    simp only [g, LQGMetric.GFFLaw.addConst_addConst, neg_add_cancel,
      LQGMetric.GFFLaw.addConst_zero']
  filter_upwards [ae_selfSmallAnnuli hQ hD P g hg,
    Uniqueness.Positivity.Witnesses.ae_addConst_eq_mul P g
      (LQGMetric.GM.isGFFPlusCont_of_isWholePlaneGFF hg.1) ξ 2 D
      (Strong.isWeakLQGMetric_of_isStrongLQGMetric hD) c] with ω hs hscale
  apply selfSmallAnnuli_of_scale (Real.exp_pos ((ξ : ℝ) * c ω)) _ hs
  intro x y
  simpa only [hinv] using hscale (x, y)

theorem whole_plane_surrounding_loops
    {ξ : Set.Ioi (0 : ℝ)} {D : DistC → LSCMetric}
    (hQ : IsLFPPExponent ξ 2) (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsWholePlaneGFF h P) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, HasShortSeparatingLoops ((D (h ω)).pt z) := by
  filter_upwards [whole_plane_small_annuli hQ hD P h hh,
    CriticalFK.P01.critical_topology hQ hD P h
      (LQGMetric.GM.isGFFPlusCont_of_isWholePlaneGFF hh)] with ω hs ht z
  exact loops_of_selfSmallAnnuli ht.2 hs z ⟨z + 1, by simp, ht.1 z (z + 1)⟩

theorem whole_plane_sampled_loops
    {ξ : Set.Ioi (0 : ℝ)} {D : DistC → LSCMetric}
    (hQ : IsLFPPExponent ξ 2) (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsWholePlaneGFF h P) (Z : Ω → ℂ) :
    ∀ᵐ ω ∂P, HasShortSeparatingLoops ((D (h ω)).pt (Z ω)) :=
  (whole_plane_surrounding_loops hQ hD P h hh).mono fun ω hω => hω (Z ω)

end CriticalFK.P03
