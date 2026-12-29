import CriticalFK.S04DefsCharts
import CriticalFK.P88Read
import MoT.S03A2M

/-! P88: the boundary measure of a field is a Borel function of the field, also at
criticality, and it is finite on compact subsets of the edge, for EVERY field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04 MoT.S03A2

theorem measurable_smul_measure {T X : Type} [MeasurableSpace T] [MeasurableSpace X] {f : T → Measure X} (hf : Measurable f)
    (a : ℝ≥0∞) : Measurable fun t => a • f t :=
  Measure.measurable_of_measurable_coe _ fun A hA => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hA).comp hf).const_mul a

theorem near_lt (n : ℕ) : S01.nearParameter n < 2 := by
  have hn : 0 < (n : ℝ) + 2 := by positivity
  have hp := one_div_pos.mpr hn
  dsimp [S01.nearParameter]; linarith

theorem edgeLen_fin (γ : ℝ) {U : Window} (I : Set ℝ) (h : Fld U) : LocalFiniteOn I (edgeLen γ I h) := by
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR I (edgeSeq γ h) ν
  · obtain ⟨ν, hν⟩ := H
    have h1 := edgeLen_spec (J := I) hν
    exact ⟨h1.1, h1.2.1⟩
  · have e : edgeLen γ I h = 0 := by unfold edgeLen; exact dite_eq_right H
    rw [e]; exact ⟨rfl, fun K _ _ => by simp⟩

theorem fin_smul {X : Type} [TopologicalSpace X] [MeasurableSpace X] {I : Set X} {μ : Measure X} (h : LocalFiniteOn I μ)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) : LocalFiniteOn I (a • μ) :=
  ⟨by simp [Measure.smul_apply, h.1], fun K hK hI => by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ha.lt_top (h.2 K hK hI)⟩

theorem below_fin {γ : ℝ} (hγ : γ < 2) {U : Window} (I : Set ℝ) (h : Fld U) : LocalFiniteOn I (boundaryBelow γ I h) :=
  fin_smul (edgeLen_fin γ I h) (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by unfold gap; linarith)).ne')

theorem critical_fin {U : Window} (I : Set ℝ) (h : Fld U) : LocalFiniteOn I (boundaryCritical U I h) := by
  by_cases H : ∃ μ, BoundarySequenceLimit I (fun n => S01.nearParameter (boundarySubsequence n)) h μ
  · have e : boundaryCritical U I h = H.choose := by unfold boundaryCritical; exact dite_eq_left H
    rw [e]; exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · have e : boundaryCritical U I h = 0 := by unfold boundaryCritical; exact dite_eq_right H
    rw [e]; exact ⟨rfl, fun K _ _ => by simp⟩

theorem initial_fin {γ : ℝ} (hγ : γ ≤ 2) {U : Window} (I : Set ℝ) (h : Fld U) : LocalFiniteOn I (boundaryInitial γ I h) := by
  unfold boundaryInitial
  split_ifs with h2
  · exact critical_fin I h
  · exact below_fin (lt_of_le_of_ne hγ h2) I h

theorem measurable_below (γ : ℝ) {U : Window} {I : Set ℝ} (hI : FlatEdge U I) :
    Measurable (boundaryBelow γ I : Fld U → Measure ℝ) :=
  measurable_smul_measure (MoT.S03A2M.edge_borel γ hI).1 _

/-- Test integrals against a Borel family of measures, finite on the support, are Borel. -/
theorem measurable_test {T : Type} [MeasurableSpace T] {ν : T → Measure ℝ} (hν : Measurable ν) {I : Set ℝ}
    (hf : ∀ t, LocalFiniteOn I (ν t)) {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) (hI : tsupport f ⊆ I) :
    Measurable fun t => ∫ x, f x ∂ν t := by
  have e : (fun t => ∫ x, f x ∂ν t) =
      fun t => (∫⁻ x, ENNReal.ofReal (f x) ∂ν t).toReal - (∫⁻ x, ENNReal.ofReal (- f x) ∂ν t).toReal := by
    funext t
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (Lib.N76_1VagueLocal.integrable_of_testFun hc hs ((hf t).2 _ hs hI))
  rw [e]
  exact ((Measure.measurable_lintegral hc.measurable.ennreal_ofReal).comp hν).ennreal_toReal.sub
    ((Measure.measurable_lintegral hc.neg.measurable.ennreal_ofReal).comp hν).ennreal_toReal

theorem measurable_boundaryCritical {U : Window} {I : Set ℝ} (hI : FlatEdge U I) :
    Measurable (boundaryCritical U I) := by
  have hl : ∀ (h : Fld U) (μ : Measure ℝ),
      BoundarySequenceLimit I (fun n => S01.nearParameter (boundarySubsequence n)) h μ ↔
      Lib.N76_1VagueLocal.LocalVague I (fun n => boundaryBelow (S01.nearParameter (boundarySubsequence n)) I h) μ :=
    fun h μ => MoT.S03A2M.vg_iff (fun K hK hKI => Eventually.of_forall fun n => (below_fin (near_lt _) I h).2 K hK hKI) μ
  have hm := Lib.N76_1VagueReader.measurable_measure_choice hI.1
    (m := fun n (h : Fld U) => boundaryBelow (S01.nearParameter (boundarySubsequence n)) I h)
    (fun n => measurable_below _ hI)
    (fun f hc hs hu n => measurable_test (measurable_below _ hI) (fun h => below_fin (near_lt _) I h) hc hs hu)
  convert hm using 1
  funext h
  unfold boundaryCritical
  by_cases H : ∃ μ, BoundarySequenceLimit I (fun n => S01.nearParameter (boundarySubsequence n)) h μ
  · have HV : ∃ μ, Lib.N76_1VagueLocal.LocalVague I
        (fun n => boundaryBelow (S01.nearParameter (boundarySubsequence n)) I h) μ := H.imp fun μ hμ => (hl h μ).1 hμ
    rw [dite_eq_left H, dite_eq_left HV]
    exact Vg.unique hI.1 H.choose_spec ((hl h _).2 HV.choose_spec)
  · have HV : ¬ ∃ μ, Lib.N76_1VagueLocal.LocalVague I
        (fun n => boundaryBelow (S01.nearParameter (boundarySubsequence n)) I h) μ := fun ⟨μ, hμ⟩ => H ⟨μ, (hl h μ).2 hμ⟩
    rw [dite_eq_right H, dite_eq_right HV]

theorem measurable_boundaryInitial (γ : ℝ) {U : Window} {I : Set ℝ} (hI : FlatEdge U I) :
    Measurable (boundaryInitial γ I : Fld U → Measure ℝ) := by
  unfold boundaryInitial
  split_ifs
  · exact measurable_boundaryCritical hI
  · exact measurable_below γ hI

/-- An open set of the line is an increasing union of compact sets. -/
theorem cpt_line {I : Set ℝ} (hI : IsOpen I) : ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ K n ⊆ I) ∧ Monotone K ∧ ⋃ n, K n = I := by
  obtain ⟨F, h1, h2, h3, h4⟩ := IsOpen.exists_iUnion_isClosed hI
  refine ⟨fun n => Metric.closedBall 0 n ∩ F n, fun n => ⟨(isCompact_closedBall _ _).inter_right (h1 n), inter_subset_right.trans (h2 n)⟩,
    fun m n h => inter_subset_inter (Metric.closedBall_subset_closedBall (by exact_mod_cast h)) (h4 h), ?_⟩
  refine subset_antisymm (iUnion_subset fun n => inter_subset_right.trans (h2 n)) fun z hz => ?_
  have hz' : z ∈ ⋃ n, F n := by rw [h3]; exact hz
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz'
  obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
  refine mem_iUnion.2 ⟨max n k, ?_, h4 (le_max_left n k) hn⟩
  rw [mem_closedBall_zero_iff]
  exact hk.trans (by exact_mod_cast le_max_right n k)

theorem measurable_restr {T X : Type} [MeasurableSpace T] [MeasurableSpace X] {f : T → Measure X} (hf : Measurable f)
    {K : Set X} (hK : MeasurableSet K) : Measurable fun t => (f t).restrict K :=
  Measure.measurable_of_measurable_coe _ fun A hA => by
    simp only [Measure.restrict_apply hA]
    exact (Measure.measurable_coe (hA.inter hK)).comp hf

/-- Images of a Borel family of locally finite measures, jointly in all parameters. -/
theorem measurable_map_local {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T] {I : Set ℝ} (hI : IsOpen I)
    {κ : T → Measure ℝ} (hκ : Measurable κ) (hf : ∀ t, LocalFiniteOn I (κ t)) {φ : T → ℝ → Y}
    (hφ : Measurable fun p : T × ℝ => φ p.1 p.2) : Measurable fun t => (κ t).map (φ t) := by
  obtain ⟨K, hK, hm, hU⟩ := cpt_line hI
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hr : ∀ n, Measurable fun t => ((κ t).restrict (K n)).map (φ t) := fun n =>
    measurable_map_family (κ := fun t => (κ t).restrict (K n)) (measurable_restr hκ (hK n).1.measurableSet)
      (fun t => ⟨by rw [Measure.restrict_apply_univ]; exact (hf t).2 _ (hK n).1 (hK n).2⟩) hφ
  have e : (fun t => (κ t).map (φ t) B) = fun t => ⨆ n, ((κ t).restrict (K n)).map (φ t) B := by
    funext t
    have h1 : Measurable (φ t) := hφ.comp (measurable_const.prodMk measurable_id)
    have h2 : κ t (φ t ⁻¹' B) = κ t (⋃ n, φ t ⁻¹' B ∩ K n) := by
      rw [← inter_iUnion, hU]
      exact (measure_inter_conull (hf t).1).symm
    rw [Measure.map_apply h1 hB, h2, Monotone.measure_iUnion fun m n h => inter_subset_inter_right _ (hm h)]
    refine iSup_congr fun n => ?_
    rw [Measure.map_apply h1 hB, Measure.restrict_apply (h1 hB)]
  rw [e]
  exact Measurable.iSup fun n => (Measure.measurable_coe hB).comp (hr n)

end CriticalFK.P88
