import CriticalFK.P03CodeDetours
import CriticalFK.P03LocalCodeLoops
import CriticalFK.P02Weyl
import CriticalFK.P46LocalLength
import CriticalFK.S02StatementsSphere

/-! Corollary 2.15(a), including orientation and a single conull event for all
regular points. Rational disks allow disconnected observation windows. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint unitInterval
open scoped ENNReal Classical
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

theorem code_curveLength_map_le {U V : Window} (d : P02.Distance U)
    (e : P02.Distance V) (j : C(V, U)) (hj : ∀ x y : V, d (j x, j y) ≤ e (x, y))
    (c : C(I, V)) : P02.curveLength d (j.comp c) ≤ P02.curveLength e c := by
  unfold P02.curveLength
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht =>
    iSup_le fun h0 => iSup_le fun hn => ?_
  refine le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht <|
    le_iSup_of_le h0 <| le_iSup_of_le hn ?_
  exact Finset.sum_le_sum fun i _ => hj _ _

theorem winding_detours_locallyAC
    (ξ : Ioi (0 : ℝ)) (D : P02.DGMetric) (hD : P02.IsCriticalDG ξ D)
    (M : P02.MetricRule) (hM : P02.LocalMetricSystem ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U) (hh : P02.LocallyAC U P h) :
    ∀ᵐ ω ∂P, ∀ x : U, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ γ : C(I, U), S02.WindsOne γ x ∧
        (∀ t, ‖(γ t : ℂ) - x‖ < ε) ∧
        P02.curveLength (M U (h ω)) γ < ENNReal.ofReal η := by
  let R := {r : P02.RationalDisk // 0 < r.2.2 ∧
    Metric.closedBall (P02.diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ)}
  let V (r : R) := P02.diskWindow r.1
  have hVU (r : R) : V r ≤ U := Metric.ball_subset_closedBall.trans r.2.2
  have hac (r : R) : P02.LocallyAC (V r) P (fun ω => restrictField (V r) (h ω)) :=
    P02.locallyAC_restrict P h hh (hVU r)
  have he (r : R) := (hM.local_length P (V r) _ (hac r)).and
    ((code_loops_locallyAC ξ D hD M hM P (V r) _ (hac r)).and
      (hM.restriction P U (V r) (hVU r) h hh))
  filter_upwards [hM.local_length P U h hh, ae_all_iff.mpr he] with ω hd hω
  intro x ε η hε hη
  obtain ⟨r, hr, hxr, hcl⟩ := P46.exists_rational_disk U.isOpen x.2
  let r' : R := ⟨r, hr, hcl⟩
  let x' : V r' := ⟨x, hxr⟩
  have hconn : IsConnected (V r' : Set ℂ) :=
    Metric.isConnected_ball (show 0 < (r.2.2 : ℝ) by exact_mod_cast hr)
  obtain ⟨c, hc, hcr, hclen⟩ := finite_code_winding_detours _ (hω r').1
    ((hω r').1.finite hconn) (hω r').2.1 x' hε hη
  let j : C(V r', U) := ⟨includeWindow (hVU r'),
    (includeWindow_openEmbedding (hVU r')).continuous⟩
  have hj (a b : V r') : M U (h ω) (j a, j b) ≤
      M (V r') (restrictField (V r') (h ω)) (a, b) := by
    rw [← (hω r').2.2 a b, P02.internalDistance_eq_library _ hd]
    exact @edist_le_internalEDist U (P02.metricSpace _ hd).toPseudoEMetricSpace _ _ _
  refine ⟨j.comp c, ⟨congrArg j hc.1, hc.2⟩, hcr, ?_⟩
  exact (code_curveLength_map_le _ _ j hj c).trans_lt hclen

theorem C2_15_detours_of (h10 : S02.L2_10) : S02.C2_15_detours := by
  intro ξ D hD Ω _ P _ U h hh
  exact winding_detours_locallyAC ξ D hD (S02.localMetric ξ D)
    (h10.2 ξ D hD).1 P U h hh

end CriticalFK.P03
