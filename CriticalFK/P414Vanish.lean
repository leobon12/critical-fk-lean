import CriticalFK.S22StatementsCalibration

/-! P414: U11.7d and L11.15, p.212, from the closed statements U11.7b, U11.7c and U11.7e.
All heights of the rescaled finite graph are multiples of `a_n`. If `a_n ≥ ε` along a subsequence,
the limiting graph has no height in `(0, ε)`; it is connected and contains a point of height zero
(every finite graph does), so all its heights vanish. Hence all finite heights vanish with
probability tending to one, against U11.7c. Neither E9.13 nor `b_n → ∞` is needed, and no
measurability of the target distance of the two marks is read from its law. -/
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalFK.P414

theorem calibrationRoot_pos (μ : Measure ℝ) (t : ℝ) : 0 < S22.calibrationRoot μ t := by
  unfold S22.calibrationRoot
  split_ifs with h
  · exact (Classical.choose_spec h.exists).1
  · exact one_pos

/-- States whose graph meets a set of heights. -/
def Meets (A : Set ℝ≥0) : Set ST3.JointWithMesh :=
  {x | ((ST3.jointGraph x.1 : Set ST3.GraphPoint) ∩ ST3.GraphPoint.height ⁻¹' A).Nonempty}

theorem graph_continuous : Continuous fun x : ST3.JointWithMesh => ST3.jointGraph x.1 :=
  (continuous_fst.comp continuous_snd : Continuous
    fun x : ST3.AreaMeasure × ST3.DistanceGraph × ST3.LoopCollection => x.2.1).comp continuous_fst

theorem height_continuous : Continuous ST3.GraphPoint.height := by
  obtain ⟨e, he⟩ := ST3.graphPoint_product_homeomorph
  have : ST3.GraphPoint.height = fun p => (e p).2.2 := by funext p; rw [he]
  rw [this]
  fun_prop

theorem meets_open {A : Set ℝ≥0} (hA : IsOpen A) : IsOpen (Meets A) :=
  (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (hA.preimage height_continuous)).preimage
    graph_continuous

theorem meets_closed {A : Set ℝ≥0} (hA : IsClosed A) : IsClosed (Meets A) :=
  (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed (hA.preimage height_continuous)).preimage
    graph_continuous

theorem finite_meets_zero {n : ℕ+} (a : ℝ≥0) (s : ST1.Sample n) :
    S22.finiteObservation a s ∈ Meets {0} := by
  refine ⟨_, ⟨((ST1.vertexGraph (ST1.representative s.1).1.val).connectedComponentMk
    (ST1.root n), (ST1.vertexGraph _).connectedComponentMk (ST1.root n)), rfl⟩, ?_⟩
  simp [ST1.graphDistance]

theorem finite_not_meets {n : ℕ+} {a ε : ℝ≥0} (h : ε ≤ a) (s : ST1.Sample n) :
    S22.finiteObservation a s ∉ Meets (Ioo 0 ε) := by
  rintro ⟨_, ⟨uv, rfl⟩, h0, h1⟩
  dsimp only at h0 h1
  rcases Nat.eq_zero_or_pos (ST1.graphDistance (ST1.representative s.1).1.val uv.1 uv.2)
    with hd | hd
  · simp [hd] at h0
  · refine absurd h1 (not_lt.mpr (h.trans (le_mul_of_one_le_right zero_le ?_)))
    exact_mod_cast hd

/-- States all of whose heights lie in `A`. -/
def Inside (A : Set ℝ≥0) : Set ST3.JointWithMesh :=
  {x | (ST3.jointGraph x.1 : Set ST3.GraphPoint) ⊆ ST3.GraphPoint.height ⁻¹' A}

theorem inside_open {A : Set ℝ≥0} (hA : IsOpen A) : IsOpen (Inside A) :=
  (NonemptyCompacts.isOpen_subsets_of_isOpen (hA.preimage height_continuous)).preimage
    graph_continuous

theorem finite_inside {n : ℕ+} {a ε : ℝ≥0} (hε : 0 < ε) (h : ε ≤ a) (s : ST1.Sample n)
    (hs : S22.finiteObservation a s ∈ Inside (Iio ε)) : S22.sampledDistance s = 0 := by
  by_contra hd
  have hd' : ST1.graphDistance (ST1.representative s.1).1.val (S22.sampledVertex s 0)
      (S22.sampledVertex s 1) ≠ 0 := fun h0 => hd (by simp [S22.sampledDistance, h0])
  refine finite_not_meets h s ⟨_, ⟨(S22.sampledVertex s 0, S22.sampledVertex s 1), rfl⟩, ?_,
    hs ⟨(S22.sampledVertex s 0, S22.sampledVertex s 1), rfl⟩⟩
  exact mul_pos (hε.trans_le h) (by exact_mod_cast Nat.pos_of_ne_zero hd')

theorem target_inside (D : ST2.DGMetric) (x : ST2.State × ST3.LoopCollection) {ε : ℝ≥0}
    (hε : 0 < ε) (h0 : S22.targetObservation D 1 x ∈ Meets {0})
    (h1 : S22.targetObservation D 1 x ∉ Meets (Ioo 0 ε)) :
    S22.targetObservation D 1 x ∈ Inside (Iio ε) := by
  set m := S22.targetMetric D 1 x.1.1
  have hg : (ST3.jointGraph (S22.targetObservation D 1 x).1 : Set ST3.GraphPoint) =
      {p | p.height = m (p.first, p.second)} := ST3.metricGraph_coe m
  obtain ⟨p, hp, hp0⟩ := h0
  rw [hg] at hp
  have hz : m (p.first, p.second) = 0 := by rw [← show p.height = _ from hp]; exact hp0
  intro q hq
  rw [hg] at hq
  change q.height < ε
  rw [show q.height = _ from hq]
  by_contra hlt
  obtain ⟨y, hy0, hy1⟩ := exists_between hε
  have hpre := (isPreconnected_univ (α := ST3.Sphere × ST3.Sphere)).image m m.continuous.continuousOn
  obtain ⟨z, -, hzy⟩ := hpre.ordConnected.out ⟨_, mem_univ _, hz⟩ ⟨_, mem_univ _, rfl⟩
    ⟨hy0.le, hy1.le.trans (not_lt.mp hlt)⟩
  refine h1 ⟨⟨z.1, z.2, m z⟩, ?_, ?_⟩
  · rw [hg]; rfl
  · change m z ∈ Ioo 0 ε
    rw [hzy]
    exact ⟨hy0, hy1⟩

theorem finite_law_zero (h1 : CriticalFK.S22.U11_7b) (n : ℕ+) (a : ℝ≥0) :
    S22.finiteJointMeasure n a (Meets {0}) = 1 := by
  have := (h1.2.1 n a).2
  have hZ : MeasurableSet (Meets {0}) := (meets_closed isClosed_singleton).measurableSet
  exact (mem_ae_iff_prob_eq_one hZ).mp ((ae_map_iff (h1.2.1 n a).1.aemeasurable hZ).mpr
    (ae_of_all _ (finite_meets_zero _)))

theorem finite_law_gap (h1 : CriticalFK.S22.U11_7b) (n : ℕ+) {a ε : ℝ≥0} (h : ε ≤ a) :
    S22.finiteJointMeasure n a (Meets (Ioo 0 ε)) = 0 := by
  unfold S22.finiteJointMeasure
  rw [Measure.map_apply (h1.2.1 n a).1 (meets_open isOpen_Ioo).measurableSet]
  convert measure_empty (μ := ST1.sampleMeasure n)
  exact eq_empty_of_forall_notMem fun x => finite_not_meets h x

theorem finite_law_inside (h1 : CriticalFK.S22.U11_7b) (n : ℕ+) {a ε : ℝ≥0} (hε : 0 < ε)
    (h : ε ≤ a) :
    S22.finiteJointMeasure n a (Inside (Iio ε)) ≤ S22.sampledDistanceLaw n {0} := by
  unfold S22.finiteJointMeasure S22.sampledDistanceLaw
  rw [Measure.map_apply (h1.2.1 n a).1 (inside_open isOpen_Iio).measurableSet,
    Measure.map_apply (h1.1 n).1 (measurableSet_singleton 0)]
  exact measure_mono fun x hx => finite_inside hε h x hx

theorem U11_7d_of (h1 : CriticalFK.S22.U11_7b) (h2 : CriticalFK.S22.U11_7c)
    (h3 : CriticalFK.S22.U11_7e) : CriticalFK.S22.U11_7d := by
  intro ξ D hD
  have hpos (n : ℕ) : 0 < S22.finiteCalibration D n := calibrationRoot_pos _ _
  by_contra hn
  obtain ⟨ε, hε, hf⟩ : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ S22.finiteCalibration D n := by
    by_contra hc
    push Not at hc
    refine hn (tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans (hpos n),
      fun a ha => ?_⟩)
    simpa using hc a ha
  obtain ⟨s, hs, hsε⟩ := extraction_of_frequently_atTop hf
  have := ST3.jointState_polish
  let _ : MetricSpace ST3.JointState := TopologicalSpace.metrizableSpaceMetric ST3.JointState
  have hmT := (h1.2.2 ξ D hD).2.2.2.2 1
  let P : ℕ → ProbabilityMeasure ST3.JointWithMesh := fun n =>
    ⟨S22.finiteJointMeasure ⟨n + 1, Nat.succ_pos n⟩ (S22.finiteCalibration D n).toNNReal,
      (h1.2.1 _ _).2⟩
  let Q : ProbabilityMeasure ST3.JointWithMesh := ⟨S22.targetJointMeasure D 1, hmT.2⟩
  have hPQ : Tendsto P atTop (𝓝 Q) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (h3 ξ D hD).2.2
  have hε' : 0 < ε.toNNReal := Real.toNNReal_pos.mpr hε
  -- the limit graph has a point of height zero
  have hZ : IsClosed (Meets {0}) := meets_closed isClosed_singleton
  have hPZ (n : ℕ) : (P n : Measure ST3.JointWithMesh) (Meets {0}) = 1 :=
    finite_law_zero h1 _ _
  have hQZ : ∀ᵐ x ∂S22.targetJointMeasure D 1, x ∈ Meets {0} := by
    have := hmT.2
    refine (mem_ae_iff_prob_eq_one hZ.measurableSet).mpr ?_
    have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPQ hZ
    simp only [hPZ, limsup_const] at h
    exact le_antisymm prob_le_one h
  have hQZ' := (ae_map_iff hmT.1.aemeasurable hZ.measurableSet).mp hQZ
  -- and none of height in (0, ε)
  have hU : IsOpen (Meets (Ioo 0 ε.toNNReal)) := meets_open isOpen_Ioo
  have hPU (k : ℕ) : (P (s k) : Measure ST3.JointWithMesh) (Meets (Ioo 0 ε.toNNReal)) = 0 :=
    finite_law_gap h1 _ (Real.toNNReal_le_toNNReal (hsε k))
  have hQU : S22.targetJointMeasure D 1 (Meets (Ioo 0 ε.toNNReal)) = 0 := by
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hPQ.comp hs.tendsto_atTop) hU
    simp only [Function.comp_apply, hPU, liminf_const] at h
    exact le_antisymm h zero_le
  have hQU' : ∀ᵐ x ∂((ST2.Pcrit : Measure ST2.State).prod
      (ST3.cle4Law : Measure ST3.LoopCollection)),
      S22.targetObservation D 1 x ∉ Meets (Ioo 0 ε.toNNReal) :=
    (ae_map_iff hmT.1.aemeasurable hU.measurableSet.compl).mp (measure_eq_zero_iff_ae_notMem.mp hQU)
  -- so all its heights are below ε
  have hW : IsOpen (Inside (Iio ε.toNNReal)) := inside_open isOpen_Iio
  have hQW : (Q : Measure ST3.JointWithMesh) (Inside (Iio ε.toNNReal)) = 1 := by
    change S22.targetJointMeasure D 1 _ = 1
    have := hmT.2
    refine (mem_ae_iff_prob_eq_one hW.measurableSet).mp ?_
    refine (ae_map_iff hmT.1.aemeasurable hW.measurableSet).mpr ?_
    filter_upwards [hQZ', hQU'] with x hx hx'
    exact target_inside D x hε' hx hx'
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hPQ.comp hs.tendsto_atTop) hW
  rw [hQW] at h
  have h' : liminf (fun k => (P (s k) : Measure ST3.JointWithMesh) (Inside (Iio ε.toNNReal))) atTop
      ≤ liminf (fun k => S22.sampledDistanceLaw ⟨s k + 1, Nat.succ_pos _⟩ {0}) atTop :=
    liminf_le_liminf (Eventually.of_forall fun k =>
      finite_law_inside h1 _ hε' (Real.toNNReal_le_toNNReal (hsε k)))
  have h0 : liminf (fun k => S22.sampledDistanceLaw ⟨s k + 1, Nat.succ_pos _⟩ {0}) atTop = 0 :=
    (h2.comp hs.tendsto_atTop).liminf_eq
  exact absurd ((h.trans h').trans h0.le) (by simp)

theorem L11_15_of (h1 : CriticalFK.S22.U11_7b) (h2 : CriticalFK.S22.U11_7c)
    (h3 : CriticalFK.S22.U11_7e) : CriticalFK.S22.L11_15 := fun ξ D hD =>
  ⟨S22.finiteCalibration D, fun _ => calibrationRoot_pos _ _, U11_7d_of h1 h2 h3 ξ D hD, h3 ξ D hD⟩

end CriticalFK.P414
