import CriticalFK.P1437Collar
import CriticalFK.P525Plan
import CriticalFK.P03SamplingBridge
import CriticalFK.P46Pasting
import CriticalFK.P46VInputs
import CriticalFK.P54
import CriticalFK.P52DerivativeCylinder

/-! P1437: `P525.Gap4`. Points off the three marks are read in the charts of the limit state;
the marks 0, 1, ∞ are ordinary points of the state before the marks were resampled. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1437

theorem sphere_area_input : S01.P2_9 :=
  P54.P2_9_of P266.limit_law.1 (P46.compact_chart_end_law P266.limit_law.1) P266.limit_law.2
    P46.compact_chart_local_limits
    (P52.U2_5_DerivativeCylinder_of P46.compact_chart_local_limits P05.U2_1_Ceiling_proved)

/-- A chart length controls the completed length of the same curve. -/
theorem lift_length_le {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {s : ST2.State}
    (h : P526.ChartRead ξ D s) (m : ℕ) (γ : C(unitInterval, P526.chartWindow m)) :
    ST2.curveLength (ST2.criticalMetric D s.1) (lift γ) ≤
      P02.curveLength (S02.localMetric ξ D (P526.chartWindow m)
        (IGBlueprint.restrictField (P526.chartWindow m) (ST2.localField 2 s.1))) γ := by
  unfold ST2.curveLength P02.curveLength
  refine iSup_mono fun n => iSup_mono fun t => iSup_mono fun _ => iSup_mono fun _ =>
    iSup_mono fun _ => Finset.sum_le_sum fun i _ => ?_
  rw [h]
  exact P526.distance_le_internal _ _ _ _

/-- One event of the critical law: collars at every point off the three marks. -/
theorem collared_ae (hC : S02.C2_15) (hP : S02.P2_16) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D) : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      ∀ z ∈ ST2.punctured, Collared (ST2.criticalMetric D s.1) z := by
  have hsub (m : ℕ) : P526.chartWindow m ≤ S01.sampledPlaneWindow := by
    have hw : (S01.sampledPlaneWindow : Set ℂ) = ({0, 1} : Set ℂ)ᶜ := by
      change interior _ = _
      exact (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq
    intro z hz
    change z ∈ (S01.sampledPlaneWindow : Set ℂ)
    rw [hw]
    intro hz'
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    rcases hz' with rfl | rfl
    · have h : 1 / ((m : ℝ) + 1) < dist (IGBlueprint.pt 0 : ST1.Sphere) (IGBlueprint.pt 0) := hz 0
      rw [dist_self] at h; linarith
    · have h : 1 / ((m : ℝ) + 1) < dist (IGBlueprint.pt 1 : ST1.Sphere) (IGBlueprint.pt 1) := hz 1
      rw [dist_self] at h; linarith
  have hloops (m : ℕ) := hC.1 ξ D hD (ST2.Pcrit : Measure ST2.State) (P526.chartWindow m) _
    (P02.locallyAC_restrict _ _
      (P46.sampledPlane_locallyAC P02.L2_10_of sphere_area_input) (hsub m))
  filter_upwards [(hP.1 ξ D hD).completion, P526.chartRead_ae hP ξ D hD, ae_all_iff.mpr hloops]
    with s hd hr hl z hz
  obtain ⟨ρ, hρ, haway⟩ := P526.curve_away (ContinuousMap.const _ z) (fun _ => hz)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
  obtain ⟨p, rfl⟩ := P526.mem_chartWindow hm (haway 0)
  refine collared_of_loops hd (U := P526.chartWindow m) (p : ℂ) fun ε η hε hη => ?_
  obtain ⟨γ, h1, h2, h3⟩ := hl m p ε η hε hη
  rw [P02.restrictField_restrict (hsub m) le_top] at h3
  exact ⟨γ, h1, h2, (lift_length_le hr m γ).trans_lt h3⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- The state before resampling and the three marks have their joint law. -/
theorem state_marks_ae (x : I01.SpatialData Ω) (hx : I01.IsCommonExtraction x)
    {Q : ST2.State × (Fin 3 → ST2.Sphere) → Prop}
    (h : ∀ᵐ q ∂ST2.stateAndMarks ST2.Pcrit, Q q) :
    ∀ᵐ ω ∂x.law, Q ((x.limit ω).1.1, x.marks ω) := by
  have hl : Measurable x.limit := hx.1.2.2.2.1
  have hπ : Measurable (fun y : S09.SphereSample => (y.1.1, y.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hm : Measurable (fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
      ((q.1.1, q.2), q.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have := P513.resampling.joint_probability
  have hlaw : x.law.map (fun ω => ((x.limit ω).1.1, x.marks ω)) =
      ST2.stateAndMarks ST2.Pcrit := by
    have h1 : x.law.map (fun ω => ((x.limit ω).1.1, x.marks ω)) =
        (x.law.map x.limit).map (fun y : S09.SphereSample => (y.1.1, y.2)) := by
      rw [Measure.map_map hπ hl]; rfl
    rw [h1, hx.1.2.2.2.2.1, P513.sampling_eq, Measure.map_map hπ hm]
    change ((ST2.stateAndMarks ST2.Pcrit).prod (ST3.cle4Law : Measure ST3.LoopCollection)).map
      Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hlaw] at h
  exact ae_of_ae_map (hπ.comp hl).aemeasurable h

theorem Gap4_of : P525.Gap4 := by
  intro _ hC hP Ω _ x hx ξ D hD c
  have hR := hP.1 ξ D hD
  have hE := collared_ae hC hP ξ D hD
  have hfst : ∀ᵐ q ∂ST2.stateAndMarks ST2.Pcrit,
      ∀ z ∈ ST2.punctured, Collared (ST2.criticalMetric D q.1.1) z := by
    rw [P03.stateAndMarks_eq_finite]
    rw [← P46.stateAndFiniteMarks_map_fst 3] at hE
    exact ae_of_ae_map measurable_fst.aemeasurable hE
  filter_upwards [P526.state_ae x hx hR.completion, P526.state_ae x hx hE,
    state_marks_ae x hx hfst, state_marks_ae x hx hR.resampled_coordinate_rule,
    state_marks_ae x hx (P03.ae_sampled_fresh_charts hC.2.1)] with ω h1 h2 h3 h4 h5
  refine collars_of_collared h1 (fun z => ?_) _
  by_cases hz : z ∈ ST2.punctured
  · exact h2 z hz
  · refine Collared.transport (ST2.normalizingMap (x.marks ω)) h4 (h3 _ fun hN => ?_)
    obtain ⟨y, hy, he⟩ := h5.2.1 hN
    exact hz ((ST2.normalizingMap (x.marks ω)).injective he ▸ hy)

end CriticalFK.P1437

#print axioms CriticalFK.P1437.Gap4_of
