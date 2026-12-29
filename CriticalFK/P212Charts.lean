import CriticalFK.P212Tame
import CriticalFK.P212Transport
import CriticalFK.S10StatementsCapture
import CriticalFK.S10StatementsField
import CriticalFK.S10StatementsFans
import CriticalFK.P202Dirichlet

/-! P212: the chart clause of P6.7 from the two clauses in the disk. The other hypotheses serve
only to keep the drawn sets in the closed disk, where the chart is defined. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P212
open S10

/-- The first two half-layers of the disk stay in the closed disk. -/
theorem ae_drawn_subset (h1 : S10.U6_1a) (h2 : S10.U6_2a) (c : ℝ) :
    ∀ᵐ h ∂gffLaw dWin (fun _ => c * heightGap),
      drawnHalfLayers dWin c h 2 ⊆ closure IGBlueprint.D := by
  have h0 := heightGap_pos
  have hT : TwoValuedMap dWin (c * heightGap) (2 * heightGap) (2 * heightGap) (fullLayer dWin c) :=
    (h1.2.1 dWin round_isDirichletDomain _ _ _ (by positivity) (by positivity) (by linarith)).1
  have hv := ae_of_ae_map (measurable_id.prodMk hT.1).aemeasurable (hT.2.2.2.1)
  filter_upwards [hv, h2 dWin round_isJordanWindow c _ Measure.AbsolutelyContinuous.rfl]
    with h ha hb
  have e := hb.2.1 1
  have hs : drawnHalfLayers dWin c h 2 ⊆ (fullLayer dWin c h).trace := by
    rw [← e]
    exact subset_union_left.trans subset_closure
  have := ha.1.2.1
  rw [points_dWin] at this
  exact hs.trans this

/-- Tameness of the chosen exploration for random marks: the exceptional geometries lie in one
Borel null set, so that Fubini applies. -/
theorem ae_tame_prod {P : Measure MarkSample} (hP : OrdinaryMarks P) (c : ℝ) (j : ℕ) :
    ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c)),
      P103.Tame (S07.signedExploration c w.1.2.1 (w.1.2.2 j) w.2).geometry := by
  have := hP.1
  have : IsProbabilityMeasure (gffLaw dWin fun _ => c) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
      (P202.admissible_of_dirichlet round_isDirichletDomain)
      ((locallyIntegrable_const _).locallyIntegrableOn _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP.2] with w hw
  rw [S07.geometry_eq c _ _ _ (ordinary_marks hw j)]
  exact ⟨(S44.steady_crit _).1, S44.half_crit _⟩

/-- Everything which the transport needs, for random marks. -/
theorem ae_inside_marks (h1 : S10.U6_1a) (h2 : S10.U6_2a)
    {P : Measure MarkSample} (hP : OrdinaryMarks P) (c : ℝ) :
    ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)),
      drawnHalfLayers dWin c w.2 2 ⊆ closure IGBlueprint.D ∧
      ∀ n, testedFullTrace w.1.1 c w.1.2.1 w.1.2.2 w.2 n ⊆ closure IGBlueprint.D := by
  have := hP.1
  have : IsProbabilityMeasure (gffLaw dWin fun _ => c * heightGap) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
      (P202.admissible_of_dirichlet round_isDirichletDomain)
      ((locallyIntegrable_const _).locallyIntegrableOn _)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_drawn_subset h1 h2 c),
    Measure.quasiMeasurePreserving_fst.ae hP.2,
    ae_all_iff.2 fun j => ae_tame_prod hP (c * heightGap) j]
    with w ha hm hb
  exact ⟨ha, fun n => closure_discT ▸ tested_subset (ordinary_marks hm) hb n⟩

/-- P6.7, chart clause, pp. 96-97. -/
theorem P6_7_charts_of (h1 : S10.P6_7_capture) (h2 : S10.P6_7_stabilization) (h3 : S10.U6_1a)
    (h4 : S10.U6_2a) : S10.P6_7_charts := by
  intro P hP hR c U f hf
  have := hP.1
  have : IsProbabilityMeasure (gffLaw dWin fun _ => c * heightGap) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
      (P202.admissible_of_dirichlet round_isDirichletDomain)
      ((locallyIntegrable_const _).locallyIntegrableOn _)
  filter_upwards [h1 P hP hR c, h2 P hP c,
    ae_inside_marks h3 h4 hP c] with w ha hb hc
  exact ⟨ha.1, ha.2, chart_stabilization hf hc.2 hc.1 hb.1,
    chart_mesh hf (fun j i b h => childDomain_subset h) hb.2⟩

end CriticalFK.P212
#print axioms CriticalFK.P212.P6_7_charts_of
