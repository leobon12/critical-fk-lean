import CriticalFK.P618Step
import CriticalFK.P38RadiusLaw
import CriticalFK.P38HeightCoupling
import CriticalFK.P38CellContainment

/-! P618: in every domain the cell of 0 stays with high probability in a ball of the size of the conformal radius. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open MoT.S05M2 (cpt rmap)
open SupercriticalConformalCovariance (IsConformalBijection)
open SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal

namespace CriticalFK.P618
open S10 P38

/-- The domain has points outside of the ball of radius `ρ`. -/
def Far (ρ : ℝ) (V : Window) : Prop := ∃ z ∈ points V, ρ < ‖z‖

theorem Far.anti {ρ ρ' : ℝ} (h : ρ' ≤ ρ) {V : Window} (hf : Far ρ V) : Far ρ' V := by
  obtain ⟨z, hz, hz'⟩ := hf
  exact ⟨z, hz, h.trans_lt hz'⟩

theorem Far.mono {ρ : ℝ} {V W : Window} (h : V ≤ W) (hf : Far ρ V) : Far ρ W := by
  obtain ⟨z, hz, hz'⟩ := hf
  exact ⟨z, h hz, hz'⟩

theorem measurableSet_far (ρ : ℝ) : MeasurableSet {V : Window | Far ρ V} := by
  have e : {V : Window | Far ρ V} = ⋃ n : ℕ, ⋃ _ : ρ < ‖denseSeq ℂ n‖, {V : Window | denseSeq ℂ n ∈ points V} := by
    ext V
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z, hz, hz'⟩
      have ho : IsOpen (points V ∩ {z : ℂ | ρ < ‖z‖}) := V.isOpen.inter (isOpen_lt continuous_const continuous_norm)
      obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open ho ⟨z, hz, hz'⟩
      exact ⟨n, hn.2, hn.1⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨_, h2, h1⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => P201.meas_mem _

theorem cell0_congr {U : Window} {A B : Layer} (h : A.trace = B.trace) : cell0 U A = cell0 U B := by
  have : P202.offL U A = P202.offL U B := by
    apply Opens.ext
    show points (P202.offL U A) = points (P202.offL U B)
    rw [P202.points_offL, P202.points_offL, h]
  unfold cell0
  rw [this]

theorem cell0_le (U : Window) (A : Layer) : cell0 U A ≤ U := fun z hz => by
  have h1 : points (cell0 U A) ⊆ points (P202.offL U A) := MoT.S05M2.cpt_sub _ _
  have := h1 hz
  rw [P202.points_offL] at this
  exact this.1

abbrev unitWin : Window := roundWindow 1

theorem good_round {r : ℝ} (hr : 0 < r) : Good (roundWindow r) := ⟨roundWindow_boundedDisk hr, mem_ball_self hr⟩

/-- The growth factor. -/
def gro (r : ℝ) : ℝ := r * (1 - r) ^ (-QuantumZipper.CA.Koebe.koebeDistExp)

theorem far_transport (h : S43.U6_1a) {U : Window} (hU : Good U) (c : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    (gffLaw U fun _ => c) {k | Far (gro r * Real.exp (lcr U)) (cell0 U (rootLayer U c k))} ≤
      (gffLaw unitWin fun _ => c) {k | Far r (cell0 unitWin (rootLayer unitWin c k))} := by
  have hD : Good unitWin := good_round one_pos
  have hDs := dsk_of hU.1 hU.2
  have hn := MoT.S05M2.rmap_isNorm hDs.disky
  set f := rmap U 0 with hfdef
  have hf : IsConformalBijection f (points unitWin) (points U) := by
    have := hn.1; rwa [hDs.cpt_eq] at this
  have hg : 0 < 2 * heightGap := by unfold heightGap; positivity
  have he := s43_twoValued_conformal_plane h hD.1 hU.1 hf c (2 * heightGap) (2 * heightGap) hg hg (by linarith)
  have hP := (rootLayer_map h.1 hU.1 c).2
  have hr' := ae_of_ae_map (measurable_id.prodMk (measurable_rootLayer h.1 U c)).aemeasurable hP.2.2.1
  have hmap := gff_map_distPullback_const (P202.admissible_of_dirichlet (Or.inl hD.1))
    (P202.admissible_of_dirichlet (Or.inl hU.1)) hf c
  have hm : MeasurableSet {k : Fld unitWin | Far r (cell0 unitWin (rootLayer unitWin c k))} :=
    ((measurable_cell0.comp (measurable_const.prodMk measurable_id)).comp (measurable_root h hD.1 c)) (measurableSet_far r)
  rw [← hmap, Measure.map_apply (measurable_distPullback hf) hm]
  refine measure_mono_ae ?_
  filter_upwards [he, hr', good_root h hU.1 hU.2 c] with k hk hkr hgood hfar
  obtain ⟨n, hnI, hn0, hne, -⟩ := hgood
  set A := rootLayer U c k with hA
  set B := conformalPullLayer unitWin U f A with hB
  show Far r (cell0 unitWin (rootLayer unitWin c (distPullback hf k)))
  rw [show cell0 unitWin (rootLayer unitWin c (distPullback hf k)) = cell0 unitWin B from cell0_congr hk.1]
  have h0D : (0 : ℂ) ∈ points unitWin := hD.2
  have hzoff : f 0 ∈ points (P201.off U A) := by
    rw [hn.2.1]; exact (P201.mem_cel.1 (P201.mem_cell.1 hn0)).1
  have hzB : (0 : ℂ) ∈ points (P201.off unitWin B) := by
    rw [conformalPullLayer_off hf]; exact ⟨h0D, hzoff⟩
  obtain ⟨i, hi⟩ := P202.exists_cell hzB
  have hzi := conformalPullLayer_image_mem_cell hf A hi
  rw [hn.2.1] at hzi
  have hij := P202.cell_unique hzi hn0
  have hbij := conformalPullLayer_cell_bijection hf A ⟨i, P202.index_of_mem hi⟩
  obtain ⟨z, hz, hz'⟩ := hfar
  rw [← hne, ← hij] at hz
  obtain ⟨w, hw, rfl⟩ := hbij.2.surjOn hz
  rw [← cell_eq_cell0 hi]
  refine ⟨w, hw, ?_⟩
  by_contra hwr
  have hwr : ‖w‖ ≤ r := not_lt.1 hwr
  have hwD : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hwr.trans_lt hr)
  have hG := QuantumZipper.CA.Koebe.norm_sub_le_growth_global hn.1.1 hn.1.2.injOn hwD
  rw [hn.2.1, sub_zero, dist_zero_right, div_one] at hG
  have hlc : ‖deriv f 0‖ = Real.exp (lcr U) := (Real.exp_log hDs.pos).symm
  refine absurd hz' (not_lt.2 (hG.trans ?_))
  rw [hlc]
  have h1 : (1 - ‖w‖) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) ≤ (1 - r) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by have := QuantumZipper.CA.Koebe.koebeDistExp_pos; linarith)
  have h2 : 0 ≤ (1 - ‖w‖) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) := Real.rpow_nonneg (by linarith) _
  calc ‖w‖ * (Real.exp (lcr U) * (1 - ‖w‖) ^ (-QuantumZipper.CA.Koebe.koebeDistExp))
      ≤ r * (Real.exp (lcr U) * (1 - r) ^ (-QuantumZipper.CA.Koebe.koebeDistExp)) := by gcongr
    _ = _ := by unfold gro; ring

/-- The height plays no role. -/
theorem far_height (h : S43.U6_1a) (r d : ℝ) :
    (gffLaw unitWin fun _ => d) {k | Far r (cell0 unitWin (rootLayer unitWin d k))} =
      (gffLaw unitWin fun _ => 0) {k | Far r (cell0 unitWin (rootLayer unitWin 0 k))} := by
  have hD : Good unitWin := good_round one_pos
  have hg : 0 < 2 * heightGap := by unfold heightGap; positivity
  have he := s43_twoValued_heightShift h (U := unitWin) (Or.inl hD.1) 0 (2 * heightGap) (2 * heightGap) d hg hg (by linarith)
  have hmap := gff_map_fieldHeightEquiv (P202.admissible_of_dirichlet (Or.inl hD.1)) 0 d
  have hm : MeasurableSet {k : Fld unitWin | Far r (cell0 unitWin (rootLayer unitWin d k))} :=
    ((measurable_cell0.comp (measurable_const.prodMk measurable_id)).comp (measurable_root h hD.1 d)) (measurableSet_far r)
  rw [zero_add] at hmap he
  rw [← hmap, Measure.map_apply (fieldHeightEquiv unitWin d).measurable hm]
  refine measure_congr ?_
  filter_upwards [he] with k hk
  refine propext ?_
  show Far r (cell0 unitWin (rootLayer unitWin d (fieldHeightEquiv unitWin d k))) ↔ _
  rw [show cell0 unitWin (rootLayer unitWin d (fieldHeightEquiv unitWin d k)) = cell0 unitWin (rootLayer unitWin 0 k) from
    cell0_congr hk.1]

theorem far_unit (h : S43.U6_1a) : Tendsto (fun n : ℕ => (gffLaw unitWin fun _ => 0)
    {k | Far (1 - 1 / ((n : ℝ) + 1)) (cell0 unitWin (rootLayer unitWin 0 k))}) atTop (𝓝 0) := by
  have hD : Good unitWin := good_round one_pos
  have := prob_gff hD.1 0
  have hc : Measurable fun k => cell0 unitWin (rootLayer unitWin 0 k) :=
    (measurable_cell0.comp (measurable_const.prodMk measurable_id)).comp (measurable_root h hD.1 0)
  have hz : (gffLaw unitWin fun _ => 0) (⋂ n : ℕ, {k | Far (1 - 1 / ((n : ℝ) + 1)) (cell0 unitWin (rootLayer unitWin 0 k))}) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_cellsInside hD.1 0 (rootLayer_map h.1 hD.1 0), good_root h hD.1 hD.2 0] with k hk hg hmem
    obtain ⟨n, hnI, hn0, hne, -⟩ := hg
    have h1 := hk n hnI
    have hcl : closure (points (cell0 unitWin (rootLayer unitWin 0 k))) ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      rw [← hne] at hz
      have h2 : (OnePoint.some z : ST3.Sphere) ∈ closure (onSphere (cell unitWin (rootLayer unitWin 0 k) n)) :=
        image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hw'⟩ := h1 h2
      rwa [← OnePoint.coe_injective hw']
    have hco : IsCompact (closure (points (cell0 unitWin (rootLayer unitWin 0 k)))) :=
      (isBounded_ball.subset hcl).isCompact_closure.of_isClosed_subset isClosed_closure (by rw [closure_closure])
    obtain ⟨z, hz, hmax⟩ := hco.exists_isMaxOn ⟨0, subset_closure (hne ▸ hn0)⟩ continuous_norm.continuousOn
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hcl hz)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hz1)
    obtain ⟨w, hw, hw'⟩ := mem_iInter.1 hmem m
    have : ‖w‖ ≤ ‖z‖ := hmax (subset_closure hw)
    linarith
  rw [← hz]
  refine tendsto_measure_iInter_atTop (fun n => (hc (measurableSet_far _)).nullMeasurableSet) ?_ ⟨0, measure_ne_top _ _⟩
  intro a b hab k hk
  refine Far.anti ?_ hk
  have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  gcongr

/-- **Uniform over all domains and heights.** -/
theorem far_small (h : S43.U6_1a) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ ∀ U, Good U → ∀ c,
    (gffLaw U fun _ => c) {k | Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k))} ≤ ε := by
  obtain ⟨n, hn⟩ := ((far_unit h).eventually (gt_mem_nhds hε)).exists
  refine ⟨max 1 (gro (1 - 1 / ((n : ℝ) + 1))), le_max_left _ _, fun U hU c => ?_⟩
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  refine le_trans (measure_mono fun k hk => ?_) ((far_transport h hU c (r := 1 - 1 / ((n : ℝ) + 1)) (by linarith) (by linarith)).trans
    ((far_height h _ c).le.trans hn.le))
  exact Far.anti (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) hk

#print axioms far_small
end CriticalFK.P618
