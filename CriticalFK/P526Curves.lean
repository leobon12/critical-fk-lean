import CriticalFK.P526Lower
import CriticalFK.P46ChartReads
import CriticalFK.P03SphereLength
import CriticalFK.P03SphereReconstruction

/-! P526, Gaps 2, 4, 5: the completed metric and the ordinary metrics of the charts. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

/-- In every chart the ordinary metric is the internal metric of the completed distance. -/
def ChartRead (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (s : ST2.State) : Prop :=
  ∀ (m : ℕ) (z w : chartWindow m), S02.localMetric ξ D (chartWindow m)
      (IGBlueprint.restrictField (chartWindow m) (ST2.localField 2 s.1)) (z, w) =
    ST2.internalDistance (ST2.criticalMetric D s.1) (IGBlueprint.pt '' (chartWindow m : Set ℂ))
      (IGBlueprint.pt (z : ℂ)) (IGBlueprint.pt (w : ℂ))

theorem chartRead_ae (hM : S02.P2_16) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D) : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ChartRead ξ D s := by
  refine ae_all_iff.mpr fun m => ?_
  filter_upwards [P706.SphereLocalMetricBridge_of ξ D hD (chartWindow m) (chartWindow_away m),
    (hM.1 ξ D hD).chart_metrics (Homeomorph.refl ST2.Sphere) P46.isMobius_id (chartWindow m)
      (chartWindow_away m)] with s h1 h2 z w
  have h := h2 z w
  rw [P46.recoordinate_id] at h
  exact (h1 z w).trans h.symm

theorem distance_le_internal (d : ST2.SphereDistance) (A : Set ST2.Sphere) (x y : ST2.Sphere) :
    ENNReal.ofReal (d (x,y)) ≤ ST2.internalDistance d A x y := by
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
  have hm : Monotone fun i : ℕ => if i = 0 then (0 : unitInterval) else 1 := by
    intro i j hij
    by_cases hi : i = 0
    · simp only [hi, ite_true]; exact unitInterval.nonneg'
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  refine le_iSup_of_le 1 (le_iSup_of_le _ (le_iSup_of_le hm (le_iSup_of_le (by simp)
    (le_iSup_of_le (by simp) ?_))))
  simp [h0, h1]

theorem chartsAbove_of {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} {ξ : Ioi (0 : ℝ)}
    {D : ST2.DGMetric} {ω : Ω} (h : ChartRead ξ D (x.state ω)) : ChartsAbove x ξ D ω := by
  intro m z w
  exact (distance_le_internal _ _ _ _).trans_eq (h m z w).symm

/-- The length of a curve in a chart is at most its length for the completed distance. -/
theorem chartLength_le {d : ST2.SphereDistance} (hc : ST2.CompletionAddsMarks d)
    {U : IGBlueprint.Window} (e : P02.Distance U)
    (he : ∀ z w : U, e (z,w) = ST2.internalDistance d (IGBlueprint.pt '' (U : Set ℂ))
      (IGBlueprint.pt (z : ℂ)) (IGBlueprint.pt (w : ℂ)))
    (g : C(unitInterval, ST2.Sphere)) (γ : C(unitInterval, U))
    (hg : ∀ t, IGBlueprint.pt (γ t : ℂ) = g t) : P02.curveLength e γ ≤ ST2.curveLength d g := by
  obtain ⟨m, ht, hm, _⟩ := hc
  let m' : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
  have hδ : (fun x y => ENNReal.ofReal (d (x, y))) = (m.edist : ST2.Sphere → ST2.Sphere → ℝ≥0∞) := by
    funext x y
    exact (congrArg ENNReal.ofReal (hm x y)).symm.trans (m.edist_dist x y).symm
  rw [P03.sphere_curveLength_eq_partition, hδ]
  refine le_of_le_of_eq ?_ (HigherDimLQGMetric.curveLengthWith_edist (P03.extendSphereCurve g) 0 1).symm
  refine iSup_le fun n => iSup_le fun t => iSup_le fun hmon => iSup_le fun _ => iSup_le fun _ => ?_
  have key := LQGMetric.MetricGeometry.sum_internalEDist_le_curveLength
    (Y := IGBlueprint.pt '' (U : Set ℂ)) (P := P03.extendSphereCurve g) (a := 0) (b := 1)
    (P03.continuous_extendSphereCurve g).continuousOn
    (fun s _ => ⟨_, (γ (projIcc 0 1 zero_le_one s)).2, hg _⟩)
    (u := fun i => (t i : ℝ)) (fun i j hij => hmon hij) (fun i => (t i).2) n
  refine (Finset.sum_le_sum fun i _ => ?_).trans key
  rw [he, hg, hg, LQGMetric.MetricGeometry.internalEDist_comm]
  refine le_of_eq ?_
  rw [P03.extendSphereCurve_coe, P03.extendSphereCurve_coe]
  exact P03.sphere_internalDistance_eq_library d m ht hm _ _ _

/-- Unmarked, distinct places near two given places, with almost the same distance. -/
theorem near_pair {d : ST2.SphereDistance} (hc : ST2.CompletionAddsMarks d) (p q : ST2.Sphere)
    {ε : ℝ} (hε : 0 < ε) : ∃ p' ∈ ST2.punctured, ∃ q' ∈ ST2.punctured, p' ≠ q' ∧
      dist p' p < ε ∧ dist q' q < ε ∧ d (p',q') < d (p,q) + ε := by
  have hden : Dense ST2.punctured := by
    have := P03.sphere_completion_dense d hc
    rwa [DenseRange, Subtype.range_val] at this
  have hcont : ContinuousAt d (p,q) := d.continuous.continuousAt
  have hev : ∀ᶠ z in 𝓝 (p,q), d z < d (p,q) + ε := hcont.eventually_lt_const (by linarith)
  rw [nhds_prod_eq] at hev
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.mp hev
  obtain ⟨p', ⟨hp1, hp2⟩, hp3⟩ := mem_closure_iff_nhds.mp (hden p) _
    (inter_mem hS (Metric.ball_mem_nhds p hε))
  have hden' : Dense (ST2.punctured \ {p'}) := hden.sdiff_singleton p'
  obtain ⟨q', ⟨hq1, hq2⟩, hq3, hq4⟩ := mem_closure_iff_nhds.mp (hden' q) _
    (inter_mem hT (Metric.ball_mem_nhds q hε))
  exact ⟨p', hp3, q', hq3, fun h => hq4 h.symm, hp2, hq2, hST (mk_mem_prod hp1 hq1)⟩

/-- A curve away from the marks stays at a positive distance from them. -/
theorem curve_away (g : C(unitInterval, ST2.Sphere)) (hg : ∀ t, g t ∈ ST2.punctured) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t i, ρ ≤ dist (g t) (ST2.standardMarks i) := by
  have key : ∀ i : Fin 3, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t, ρ ≤ dist (g t) (ST2.standardMarks i) := by
    intro i
    obtain ⟨t0, _, h0⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := unitInterval))
      (g.continuous.dist (continuous_const (y := ST2.standardMarks i))).continuousOn
    refine ⟨dist (g t0) (ST2.standardMarks i), dist_pos.mpr fun h => hg t0 ⟨i, h.symm⟩, fun t => ?_⟩
    exact h0 (mem_univ t)
  choose ρ h0 h1 using key
  refine ⟨min (ρ 0) (min (ρ 1) (ρ 2)), lt_min (h0 0) (lt_min (h0 1) (h0 2)), fun t i => ?_⟩
  refine le_trans ?_ (h1 i t)
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Almost shortest curves exist in the ordinary charts of the critical sphere. -/
theorem shortCurves_ae (hM : S02.P2_16) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D) : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ShortCurves ξ D s := by
  have hR := hM.1 ξ D hD
  filter_upwards [hR.completion, hR.intrinsic, hR.length, chartRead_ae hM ξ D hD]
    with s hc hi hl hr p q ε hε
  obtain ⟨p', hp, q', hq, hne, h1, h2, h3⟩ := near_pair hc p q (half_pos hε)
  have h0 : 0 ≤ ST2.criticalMetric D s.1 (p',q') := P03.sphereDistance_nonneg hc p' q'
  have hlt : ST2.internalDistance (ST2.criticalMetric D s.1) ST2.punctured p' q' <
      ENNReal.ofReal (ST2.criticalMetric D s.1 (p,q) + ε) := by
    rw [← hl p' hp q' hq, ← hi p' hp q' hq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨g, hg⟩ := iInf_lt_iff.mp hlt
  obtain ⟨g0, hg⟩ := iInf_lt_iff.mp hg
  obtain ⟨g1, hg⟩ := iInf_lt_iff.mp hg
  obtain ⟨gp, hg⟩ := iInf_lt_iff.mp hg
  obtain ⟨ρ, hρ, haway⟩ := curve_away g gp
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
  choose f hf using fun t : unitInterval => mem_chartWindow hm (haway t)
  have hemb : IsEmbedding fun z : chartWindow m => (IGBlueprint.pt (z : ℂ) : ST1.Sphere) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  have hfc : Continuous f := by
    refine hemb.isInducing.continuous_iff.mpr ?_
    have : (fun z : chartWindow m => (IGBlueprint.pt (z : ℂ) : ST1.Sphere)) ∘ f = g := funext hf
    rw [this]; exact g.continuous
  refine ⟨m, ⟨f, hfc⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : f 0 = f 1 := h
    refine hne ?_
    rw [← g0, ← g1, ← hf 0, ← hf 1, h']
  · change dist (IGBlueprint.pt (f 0 : ℂ)) p < ε
    rw [hf 0, g0]; linarith
  · change dist (IGBlueprint.pt (f 1 : ℂ)) q < ε
    rw [hf 1, g1]; linarith
  · exact (chartLength_le hc _ (hr m) g ⟨f, hfc⟩ hf).trans hg.le

/-- The lower comparison at almost every sample point. -/
theorem lowerAE_of (hP : I01.P8_5) (hM : S02.P2_16) : LowerAE := by
  intro Ω _ x hx ξ D hD c hc hr
  filter_upwards [flagFine_ae hP x hx, chartsRigid_ae hr, state_ae x hx (chartRead_ae hM ξ D hD),
    isDist_ae x hx D (hM.1 ξ D hD)] with ω h1 h2 h3 h4
  exact lowerAll_of_local h4 h1 (lowerLocal_of_charts h1 h2 (chartsAbove_of h3))

/-- The upper comparison with free ends at almost every sample point. -/
theorem upperAE_of (hM : S02.P2_16) : UpperAE := by
  intro Ω _ x hx ξ D hD c hc hr
  filter_upwards [chartsRigid_ae hr, state_ae x hx (shortCurves_ae hM ξ D hD),
    isDist_ae x hx D (hM.1 ξ D hD)] with ω h1 h2 h3
  exact upperFree_of_curves h3 h1 h2

end CriticalFK.P526
