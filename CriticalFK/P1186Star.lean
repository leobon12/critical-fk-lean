import CriticalFK.P1186Cell
import CriticalFK.P1186Geometry
import CriticalFK.P1186Swap

/-! P1186, part 6: STAR in one direction. The extremal theorem is applied in a
fixed chart of the ROOT `U`, to the whole generation below the depth of the
parent cell. Nothing has to be conditioned on the random parent. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P1186
open S10 P801 P25

variable {Ω : Type} {𝒢 𝒦 flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
theorem measurable_state_record {V : Window} {h : Ω → Fld V} {T : Ω → Hierarchy} (s : Address) :
    Measurable[cellRecord V h T s] fun ω => (T ω).state s := by
  have h1 : Measurable[MeasurableSpace.comap (fun ω => ((T ω).state s, (T ω).2.2 s)) inferInstance]
      fun ω => (T ω).state s := measurable_fst.comp (comap_measurable _)
  exact h1.mono (le_sup_left.trans le_sup_left) le_rfl

/-- The recorded event: contained cells, a ball of the smaller cell, and a height gap. -/
def starEvent (O : Window) (G : Set Ω) {U : Window} (T R : Ω → Hierarchy) (s t : Address)
    (K : Set ℂ) (σ : ℝ) (g : Ω → Fld U) (θ : Test U) : Set Ω :=
  cellEvent O G T R s t ∩ ({ω | nodeWindow (T ω) s ⊓ nodeWindow (R ω) t = nodeWindow (R ω) t} ∩
    ({ω | K ⊆ points (nodeWindow (R ω) t)} ∩
      {ω | 2 * heightGap ≤ σ * (g ω θ - nodeHeight (T ω) s)}))

omit mΩ in
theorem measurable_starEvent {𝓛 : MeasurableSpace Ω} {O : Window} {G : Set Ω} {U : Window}
    {T R : Ω → Hierarchy} {s t : Address} {K : Set ℂ} {g : Ω → Fld U} {θ : Test U}
    (h1 : MeasurableSet (cellEvent O G T R s t))
    (h2 : Measurable fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)
    (h3 : Measurable fun ω => nodeWindow (R ω) t) (h4 : Measurable fun ω => g ω θ)
    (h5 : Measurable fun ω => nodeHeight (T ω) s) (hK : IsCompact K) (σ : ℝ) :
    MeasurableSet (starEvent O G T R s t K σ g θ) :=
  h1.inter ((Lib.N79_1Rul.Cry.measurableSet_eq h2 h3).inter
    ((h3 (Lib.N2_3.measurableSet_subset_window hK)).inter
      (measurableSet_le measurable_const ((h4.sub h5).const_mul σ))))

theorem star_fixed (hF : S43.U6_1a) (hj : JointLocality) (hX : X6.Extremal) {U V O : Window}
    (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {c d : ℝ} {h : Ω → Fld U} {k : Ω → Fld V}
    {T R : Ω → Hierarchy} {G : Set Ω}
    (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G) (s t : Address) {y : ℂ} {r : ℝ}
    (hr : 0 < r) (hyU : closedBall y r ⊆ points U) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      nodeWindow (R ω) t ≤ nodeWindow (T ω) s → closedBall y r ⊆ points (nodeWindow (R ω) t) →
      2 * heightGap ≤ σ * (a.alignedHeight (nodeHeight (R ω) t) - nodeHeight (T ω) s) →
      ∃ i, (T ω).active (i :: s) ∧ nodeWindow (R ω) t ≤ nodeWindow (T ω) (i :: s) := by
  have := hp.probability
  have hm := hp.left.1
  have hlaw := P1019.fullGibbs_field_law hF hp.left
  have hlawR := P1019.fullGibbs_field_law hF hp.right
  obtain ⟨φ, hφ⟩ := P25.exists_chart hU
  obtain ⟨θ, hθ, hθ1⟩ := exists_unit_test hr hyU
  obtain ⟨g, v, hrec, hval⟩ := hj.2 Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
  -- facts on the two trees
  have hdisk := P38.s43_ae_node_boundedDisk hF hV d
  rw [← hlawR] at hdisk
  have hcells := P203.ae_generationCells hF hU c
  have hsteps := P203.ae_node_labelSteps hF.1 hU c
  rw [← hlaw] at hcells hsteps
  have hT := P1019.ae_fullGibbs_sample hF hp.left
  have hR := P1019.ae_fullGibbs_sample hF hp.right
  -- the recorded event
  let W : Ω → Window := fun ω => nodeWindow (R ω) t
  let E := starEvent O G T R s t (closedBall y r) σ g θ
  have hJ : (jointCellRecord flags U V h k T R s t) ≤ mΩ := hrec.1.le
  have hsT : Measurable[(jointCellRecord flags U V h k T R s t)] fun ω => (T ω).state s :=
    (measurable_state_record s).mono (le_sup_right.trans le_sup_left) le_rfl
  have hsR : Measurable[(jointCellRecord flags U V h k T R s t)] fun ω => (R ω).state t :=
    (measurable_state_record t).mono le_sup_right le_rfl
  have hW : Measurable[(jointCellRecord flags U V h k T R s t)] W := measurable_fst.comp hsR
  have hgθ : Measurable[(jointCellRecord flags U V h k T R s t)] fun ω => g ω θ :=
    (LQGMetric.measurable_distOn_apply θ).comp hrec.1.gm
  have hq : Measurable[(jointCellRecord flags U V h k T R s t)] fun ω => nodeHeight (T ω) s := measurable_snd.comp hsT
  have hE : MeasurableSet[(jointCellRecord flags U V h k T R s t)] E :=
    measurable_starEvent hrec.1.success hrec.1.om hW hgθ hq (isCompact_closedBall y r) σ
  -- the mean on the event is one recorded constant
  have hmean : ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t → W ω ≤ nodeWindow (T ω) s →
      closedBall y r ⊆ points (W ω) → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      g ω θ = a.alignedHeight (nodeHeight (R ω) t) ∧
        ∀ ψ : Test U, tsupport ψ ⊆ points (W ω) → g ω ψ = ∫ z, g ω θ * ψ z := by
    filter_upwards [hrec.2, hval] with ω h1 h2 hω hWQ hb a
    have he : nodeWindow (T ω) s ⊓ nodeWindow (R ω) t = W ω := inf_eq_right.2 hWQ
    have h3 := (h1 hω).2
    rw [he] at h3
    have h4 : ∀ ψ : Test U, tsupport ψ ⊆ points (W ω) →
        g ω ψ = ∫ z, a.alignedHeight (nodeHeight (R ω) t) * ψ z := fun ψ hψ => by
      rw [h3 ψ hψ]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport ψ
      · simp only [h2 hω a hWQ z (hψ hz)]
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have h5 : g ω θ = a.alignedHeight (nodeHeight (R ω) t) := by
      rw [h4 θ (hθ.trans hb), integral_const_mul, hθ1, mul_one]
    exact ⟨h5, fun ψ hψ => by rw [h5]; exact h4 ψ hψ⟩
  have hcellfacts : ∀ᵐ ω ∂P, ω ∈ E → W ω ≤ U ∧ S43.BoundedDisk (W ω) ∧
      ∀ ψ : Test U, tsupport ψ ⊆ points (W ω) → g ω ψ = ∫ z, g ω θ * ψ z := by
    filter_upwards [hmean, hp.aligned, ae_of_ae_map hp.right.1.aemeasurable hdisk, hR]
      with ω h1 h2 h3 h4 hω
    obtain ⟨a⟩ := h2 hω.1.1
    refine ⟨hω.1.2.2.2.2.trans a.left_le, ?_, (h1 hω.1 (inf_eq_right.1 hω.2.1) hω.2.2.1 a).2⟩
    have h5 : (R ω).active t := hω.1.2.2.1
    rw [h4] at h5
    have h6 := h3 t (by simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq,
      P38.s43_activeNode] using h5)
    change S43.BoundedDisk (nodeWindow (R ω) t)
    rw [h4]
    change S43.BoundedDisk (S43.nodeState V d (k ω) t).1
    rwa [P38.s43_nodeState]
  have hB := lset_cell hφ hU hJ (c := c) hm hE hrec.1.gm hW (e := fun ω => g ω θ)
    (fun F hF' hFE ψ => by
      rw [hrec.1.cond F hF' (hFE.trans inter_subset_left) ψ]
      refine setIntegral_congr_fun (hJ _ hF') fun ω hω => ?_
      have : nodeWindow (T ω) s ⊓ nodeWindow (R ω) t = W ω := (hFE hω).2.1
      simp only [this]) hcellfacts
  have hA := lset_generation hφ hF hU hm hlaw s.length
  have hGFF := P25.isGFF_fieldH hφ hU.2 hm hlaw
  have hgen := ae_generation hF hU hm hlaw s.length
  -- the union
  have hci : LQGMetric.CondIndepEv
      (MeasurableSpace.comap (fun ω => fieldH hφ c (h ω)) inferInstance)
      (MeasurableSpace.comap (fun ω => P203.generationLayer U c s.length (h ω)) inferInstance)
      (revealOff (jointCellRecord flags U V h k T R s t) E hE) P := by
    refine condIndepEv_of_le ((measurable_fieldH hφ c).comp hm).comap_le ?_ (revealOff_le hE)
    refine le_trans ?_ (comap_field_le hφ c h)
    exact measurable_iff_comap_le.1
      ((P203.generationLayer_reveals hF hU c s.length).meas.comp (comap_measurable h))
  have hsc : ∀ᵐ ω ∂P, ∀ z ∈ QuantumZipper.H \
      (setH φ (P203.generationLayer U c s.length (h ω)).trace ∪ setH φ (cutSet E W ω)),
      IsSimplyConnected (connectedComponentIn (QuantumZipper.H \
        (setH φ (P203.generationLayer U c s.length (h ω)).trace ∪ setH φ (cutSet E W ω))) z) := by
    filter_upwards [hgen, hcellfacts] with ω h1 h2
    refine union_cells hφ hU (Layer.closed _).isClosed (cutSet_closed E W ω) h1.1.2.2.2 ?_
    by_cases hω : ω ∈ E
    · rw [cutSet, ite_eq_left hω, union_eq_self_of_subset_right
        (compl_subset_compl.2 (h2 hω).1 : (points U)ᶜ ⊆ (points (W ω))ᶜ)]
      exact (P201.dirichlet_iff1.1 (h2 hω).2.1).2.2
    · rw [cutSet, ite_eq_right hω, univ_union]
      exact isConnected_univ
  obtain ⟨gC, vC, hC⟩ := hj.1 Ω _ _ P _ _ _ _ _ _ _ hGFF hA hB hci hsc
  -- a point of the chart which misses the generation
  obtain ⟨z, hzO, hzA⟩ : ∃ z ∈ H ∩ φ ⁻¹' ball y r,
      ∀ᵐ ω ∂P, z ∉ setH φ (P203.generationLayer U c s.length (h ω)).trace := by
    have hd := Measure.dense_of_ae (ae_notMem_generation hφ hF hU hm hlaw s.length)
    have ho : IsOpen (H ∩ φ ⁻¹' ball y r) :=
      hφ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H isOpen_ball
    obtain ⟨x, hx, hxy⟩ := hφ.2.surjOn (hyU (mem_closedBall_self hr.le))
    obtain ⟨z, h1, h2⟩ := hd.inter_open_nonempty _ ho
      ⟨x, hx, by rw [mem_preimage, hxy]; exact mem_ball_self hr⟩
    exact ⟨z, h1, h2⟩
  have hzW : ∀ ω ∈ E, φ z ∈ points (W ω) := fun ω hω =>
    hω.2.2.1 (ball_subset_closedBall hzO.2)
  -- the parent seen in the field coordinates
  have hparent : ∀ᵐ ω ∂P, (T ω).active s → P38.ActiveNode U c (h ω) s ∧
      nodeWindow (T ω) s = (P38.nodeState U c (h ω) s).1 ∧
      nodeHeight (T ω) s = (P38.nodeState U c (h ω) s).2 := by
    filter_upwards [hT] with ω h1 h2
    rw [h1] at h2 ⊢
    refine ⟨by simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq,
      P38.s43_activeNode] using h2, ?_, ?_⟩
    · change (S43.nodeState U c (h ω) s).1 = _
      rw [P38.s43_nodeState]
    · change (S43.nodeState U c (h ω) s).2 = _
      rw [P38.s43_nodeState]
  have hcomp := P1020.ae_component_subset hX _ _ _ P _ _ _ _ _ _ _ _ vC hGFF hA hB hC
    le_sup_left le_sup_right (genK c s.length) (genK_pos c _)
    (fun δ hδ w => ae_of_all _ fun ω => pt_bound hφ (genK_pos c _).le _ δ hδ w) z hzO.1 hzA E
    (revealOff_self hJ hE)
    (ae_of_all _ fun ω hω hz => by
      have := hz.2
      rw [cutSet, ite_eq_left hω] at this
      exact this (hzW ω hω)) σ hσ (by
    filter_upwards [hgen, hcellfacts, ae_of_ae_map hm.aemeasurable hcells,
      ae_of_ae_map hm.aemeasurable hsteps, hparent] with ω h1 h2 h3 h4 h5 hω w hw hwA
    have hw1 : w ∈ H \ setH φ (cutSet E W ω) := connectedComponentIn_subset _ _ hw
    rw [setH_compl hφ, cutSet_compl hω (h2 hω).1] at hw1
    have hwU : φ w ∈ points U := (h2 hω).1 hw1.2
    have hwo : φ w ∈ P201.off U (P203.generationLayer U c s.length (h ω)) :=
      ⟨hwU, fun hh => hwA ⟨hw1.1, hh⟩⟩
    obtain ⟨hs1, hs2, hs3⟩ := h5 hω.1.2.1
    have hwQ : φ w ∈ points (P38.nodeState U c (h ω) s).1 := by
      rw [← hs2]; exact (inf_eq_right.1 hω.2.1 : W ω ≤ _) hw1.2
    obtain ⟨i, hi, he⟩ := child_of_generation (h3 s.length) hwQ hwo
    have hlab := h4 s hs1 i hi.2
    have hval' : valH φ U (genK c s.length) c (P203.generationLayer U c s.length (h ω)) w =
        (P38.nodeState U c (h ω) (i :: s)).2 - c := by
      rw [valH, lm_of_bound h1.2 hwo, he, P202.layerMean_of_mem
        (P201.mem_cell.2 (P201.mem_cel_ix hwo))]
    change (P38.nodeState U c (h ω) (i :: s)).2 = _ ∨
      (P38.nodeState U c (h ω) (i :: s)).2 = _ at hlab
    have hgap : 2 * heightGap ≤ σ * (g ω θ - nodeHeight (T ω) s) := hω.2.2.2
    rw [hs3] at hgap
    have hpos := P201.gap_pos
    rw [hval']
    rcases hσ with rfl | rfl <;> rcases hlab with hl | hl <;> rw [hl] <;> linarith)
  -- conclusion on the sample space
  filter_upwards [hcomp, hzA, hcellfacts, hmean, ae_of_ae_map hm.aemeasurable hcells, hparent, hT]
    with ω h1 h2 h3 h4 h5 h6 h7 hω a hWQ hb hgap
  have hωE : ω ∈ E := ⟨hω, inf_eq_right.2 hWQ, hb, by
    change _ ≤ σ * (g ω θ - _)
    rw [(h4 hω hWQ hb a).1]; exact hgap⟩
  obtain ⟨hWU, hWd, -⟩ := h3 hωE
  have hzo : φ z ∈ P201.off U (P203.generationLayer U c s.length (h ω)) :=
    ⟨hWU (hzW ω hωE), fun hh => h2 ⟨hzO.1, hh⟩⟩
  obtain ⟨hs1, hs2, -⟩ := h6 hω.2.1
  obtain ⟨i, hi, he⟩ := child_of_generation (h5 s.length)
    (by rw [← hs2]; exact hWQ (hzW ω hωE)) hzo
  have hsub : points (W ω) ⊆ φ '' connectedComponentIn
      (H \ setH φ (P203.generationLayer U c s.length (h ω)).trace) z :=
    (cell_component hφ hWU (P201.dirichlet_iff1.1 hWd).1.isPreconnected
      (cutSet_compl hωE hWU) hzO.1 (hzW ω hωE)).trans (image_mono (h1 hωE))
  have hzin : z ∈ H \ setH φ (P203.generationLayer U c s.length (h ω)).trace := ⟨hzO.1, h2⟩
  have hcel := subset_cel (U := U) (A := P203.generationLayer U c s.length (h ω))
    (isPreconnected_connectedComponentIn.image φ (hφ.1.continuousOn.mono
      ((connectedComponentIn_subset _ _).trans sdiff_subset)))
    ((image_mono (connectedComponentIn_subset _ _)).trans (setH_image hφ _).subset)
    (mem_image_of_mem φ (mem_connectedComponentIn hzin))
  refine ⟨i, ?_, ?_⟩
  · rw [h7]
    simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq, P38.s43_activeNode] using hi
  · have e : nodeWindow (T ω) (i :: s) = (P38.nodeState U c (h ω) (i :: s)).1 := by
      rw [h7]
      change (S43.nodeState U c (h ω) (i :: s)).1 = _
      rw [P38.s43_nodeState]
    rw [e, he]
    exact hsub.trans hcel

end CriticalFK.P1186
