import CriticalFK.P03CurveLoop
import CriticalFK.P03AllPoints
import CriticalFK.P01Topology
import SupercriticalLQGUniqueness.Uniqueness.Toolkit.MetricLemmas

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2
namespace CriticalFK.P03

/-- The trace-separation version is exactly what finite-point surgery needs. -/
theorem loops_of_selfSmallAnnuli {D : LSCMetric} (hp : IsHomeomorph D.pt)
    (hs : PfeAxioms.SelfSmallAnnuli D univ) (z : ℂ)
    (hz : PfeWeyl.IsNonsingular D z) : HasShortSeparatingLoops (D.pt z) := by
  intro U hU ε hε
  have hV : D.pt ⁻¹' U ∈ 𝓝 z := hp.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨A, hzA, hAr, hcost⟩ := hs z (mem_univ _) hz (ε / 2) (half_pos hε)
    (r / 2) (half_pos hr)
  unfold aroundDist at hcost
  simp only [iInf_lt_iff, exists_prop] at hcost
  obtain ⟨P, a, b, hP, htr, hsep, hlen⟩ := hcost
  obtain ⟨v, β, hβlen, hβrange⟩ := closed_curve_from_trace hP.1 hP.2
  have hball : Metric.ball A.center A.outerRadius ⊆ Metric.ball z r := by
    intro w hw
    have h1 := Metric.mem_ball.1 hw
    have h2 := dist_triangle w A.center z
    rw [dist_comm A.center z] at h2
    apply Metric.mem_ball.2
    linarith [A.innerRadius_lt_outerRadius]
  have hβtr : range β ⊆ D.pt '' A.toSet := by
    rw [hβrange]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨P t, htr t ht, rfl⟩
  refine ⟨v, β, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨w', hw', rfl⟩ := hβtr hw
    refine ⟨hrU (hball hw'.1), ?_⟩
    intro he
    have he' : w' = z := he
    subst w'
    exact hw'.2 (subset_closure (Metric.mem_ball.2 hzA))
  · rw [hβlen]
    calc D.len P a b + D.len P a b
        < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hlen hlen
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; congr 1; ring
  · intro x hx γ
    let e : ℂ ≃ₜ D.Space := hp.homeomorph D.pt
    have hex : D.pt (e.symm x) = x := e.apply_symm_apply x
    have hez : e.symm (D.pt z) = z := e.symm_apply_apply z
    let γ' : Path z (e.symm x) := (γ.symm.map e.symm.continuous).cast hez.symm rfl
    have hxA : e.symm x ∈ (Metric.ball A.center A.outerRadius)ᶜ := by
      intro hx'
      apply hx
      rw [← hex]
      exact hrU (hball hx')
    obtain ⟨w, ⟨t, ht⟩, hw⟩ :=
      (LQGMetric.Disconnects.closedBall_compl_ball A.innerRadius_lt_outerRadius.le
        (disconnects_implies_path_disconnects hsep)) z (e.symm x) γ'
        (Metric.mem_closedBall.2 hzA.le) hxA
    have hwp : D.pt w ∈ range β := by
      rw [hβrange]
      obtain ⟨s, hs, hsw⟩ := hw
      exact ⟨s, hs, congrArg D.pt hsw⟩
    refine ⟨unitInterval.symm t, ?_⟩
    have ht' : D.pt w = γ (unitInterval.symm t) := by
      rw [← ht]
      change e (e.symm (γ (unitInterval.symm t))) = γ (unitInterval.symm t)
      exact e.apply_symm_apply _
    rwa [ht'] at hwp

/-- C2.15(a) on one event, with every point quantified inside the event. -/
theorem ae_surrounding_loops
    {ξ : Set.Ioi (0 : ℝ)} {D : LQGMetric.DistC → LSCMetric}
    (hQ : IsLFPPExponent ξ 2) (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : IsNormalizedWholePlaneGFF h P) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, HasShortSeparatingLoops ((D (h ω)).pt z) := by
  filter_upwards [ae_selfSmallAnnuli hQ hD P h hh,
    CriticalFK.P01.critical_topology hQ hD P h
      (LQGMetric.GM.isGFFPlusCont_of_isWholePlaneGFF hh.1)] with ω hs ht z
  apply loops_of_selfSmallAnnuli ht.2 hs z
  exact ⟨z + 1, by simp, ht.1 z (z + 1)⟩

/-- Every field-dependent sample, hence every area sample, inherits the loops.
There is no independence or density assumption on the sample. -/
theorem ae_sampled_surrounding_loops
    {ξ : Set.Ioi (0 : ℝ)} {D : LQGMetric.DistC → LSCMetric}
    (hQ : IsLFPPExponent ξ 2) (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : IsNormalizedWholePlaneGFF h P) (Z : Ω → ℂ) :
    ∀ᵐ ω ∂P, HasShortSeparatingLoops ((D (h ω)).pt (Z ω)) :=
  (ae_surrounding_loops hQ hD P h hh).mono fun ω hω => hω (Z ω)

end CriticalFK.P03
