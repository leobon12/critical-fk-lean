import CriticalFK.P464Right
import CriticalFK.P201Green
import CriticalFK.P212Image
import IGBlueprint.Lib.N24_3FinStop
import IGBlueprint.Lib.N21_2FinLevel

/-! P464, part 3: the conditional character of the field given the exploration up to the time `t` is right continuous at each time without a
loop (`val_right`); the layer is valid (`valid_rev`) and has the right labels (`rule_rev`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint TopologicalSpace LQGMetric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464
open S05 S44
open S07 (geometricMarks CompletedPositive)

variable {c : ℝ} {x y : ℂ} {g : Geometry} {T t : ℝ≥0}

/-- The conditional character, for a layer. -/
def chr (φ : Test dWin) (A : S10.Layer) : ℂ :=
  charGaussian (∫ z, S10.layerMean dWin A z * φ z) (greenCov (IGBlueprint.D \ A.trace) φ φ)

theorem norm_chr_le (φ : Test dWin) {A : S10.Layer} (h : 0 ≤ greenCov (IGBlueprint.D \ A.trace) φ φ) : ‖chr φ A‖ ≤ 1 := by
  unfold chr charGaussian
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp
  linarith

section
variable (R : Reg (geometricMarks x y) g)
include R

theorem off_D (t : ℝ≥0) : IGBlueprint.D \ (revealedLayer c x y g t).trace = Off x y g t := by
  rw [← off_rev R (c := c) t, points_disk]

omit R in
theorem disk_adm : ZBAdmissible dWin := P201.adm (by rw [points_disk]; exact Metric.isBounded_ball)

theorem green_right (φ : Test dWin) : Tendsto (fun t => greenCov (Off x y g t) φ φ) (𝓝[≥] T) (𝓝 (greenCov (Off x y g T) φ φ)) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hA : Lib.N22_1Fin.Anch (⟨Off x y g T, off_open R T⟩ : Opens ℂ) := by
    have h0 : ((dWin : Opens ℂ) : Set ℂ).Nonempty := ⟨0, by
      show (0 : ℂ) ∈ points dWin; rw [points_disk]; exact Metric.mem_ball_self one_pos⟩
    refine (Lib.N22_1Fin.anch_of_adm disk_adm h0).mono fun z hz => ?_
    show z ∈ points dWin; rw [points_disk]; exact hz.1
  let φ' : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, by simp⟩
  have h1 := Lib.N24_3Fin.green_exhaust (A := ⟨Off x y g T, off_open R T⟩)
    (An := fun n => ⟨Off x y g (max (u n) T), off_open R _⟩) hA (fun n => R.room _) (fun n => off_anti (le_max_right _ _))
    (fun K hK hKA => ?_) φ'
  · refine h1.congr' ?_
    filter_upwards [hu.eventually self_mem_nhdsWithin] with n hn
    show greenCov (Off x y g (max (u n) T)) φ φ = greenCov (Off x y g (u n)) φ φ
    rw [max_eq_left hn]
  · filter_upwards [hu.eventually (ev_off R hK hKA), hu.eventually self_mem_nhdsWithin] with n hn h2
    show K ⊆ Off x y g (max (u n) T)
    rwa [max_eq_left h2]

theorem mean_rgt (h0 : ZeroGap g T) (φ : Test dWin) :
    Tendsto (fun t => ∫ z, S10.layerMean dWin (revealedLayer c x y g t) z * φ z) (𝓝[≥] T)
      (𝓝 (∫ z, S10.layerMean dWin (revealedLayer c x y g T) z * φ z)) := by
  have hΦ : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (|c| + 2 * S10.heightGap) * |φ z|)
    (Eventually.of_forall fun t => ((P202.measurable_layerMean_z _ _).mul φ.continuous.measurable).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun z => ?_) (hΦ.abs.const_mul _) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_mean_le t z) (abs_nonneg _)
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [ev_mean R (c := c) h0 z] with t ht
    rw [ht]

/-- **The conditional character is right continuous.** -/
theorem chr_right (h0 : ZeroGap g T) (φ : Test dWin) :
    Tendsto (fun t => chr φ (revealedLayer c x y g t)) (𝓝[≥] T) (𝓝 (chr φ (revealedLayer c x y g T))) := by
  have h1 := green_right R (T := T) φ
  have h2 := mean_rgt R (c := c) h0 φ
  unfold chr
  simp only [off_D R]
  have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  exact (hc.tendsto _).comp (h2.prodMk_nhds h1)

theorem green_nn (φ : Test dWin) (t : ℝ≥0) : 0 ≤ greenCov (IGBlueprint.D \ (revealedLayer c x y g t).trace) φ φ := by
  rw [off_D R]
  exact Lib.N26_1Fin.greenCov_nonneg (A := ⟨Off x y g t, off_open R t⟩) disk_adm
    (fun z hz => by show z ∈ points dWin; rw [points_disk]; exact hz.1) φ

/-! ## The layer -/

theorem valid_rev (t : ℝ≥0) : S10.ValidLayer dWin (revealedLayer c x y g t) := by
  refine ⟨?_, ?_, fun n hn => ?_, fun z hz => P202.exists_cell hz, fun n m hnm => ?_⟩
  · rw [rev_trace, points_disk]; exact subset_union_left.trans subset_closure
  · rw [rev_trace, points_disk]
    refine closure_minimal (union_subset frontier_subset_closure ?_) isClosed_closure
    rintro _ ⟨s, -, rfl⟩
    rw [P212.closure_D]; exact R.mem s
  · rw [cell_rev R hn]
    exact isConnected_connectedComponentIn_iff.2 ((index_rev R t n).1 hn).1
  · exact disjoint_left.2 fun z h1 h2 => hnm (P202.cell_unique h1 h2)

theorem rule_rev (t : ℝ≥0) (n : ℕ) : LabelRule c x y g t (revealedLayer c x y g t) n :=
  labelRule_revealed fun h => side_unique R h.1 h.2

end

end CriticalFK.P464
