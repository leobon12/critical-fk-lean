import CriticalFK.P1180Tests
import CriticalFK.P211Kernel
import IGBlueprint.Lib.N37_4FinTipHar

/-! P1208: countably many directions, dense in the energy space of every admissible window, and
a measurable choice of a direction close to the projection of a test. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N37_4Fin hiding up
open InteractingSLE.GFF
open scoped Real ENNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

theorem lap_zsT {W : Window} (u : Test W) : (lap (zsT u) : ℂ → ℝ) = lapT W u :=
  funext fun z => (lapT_apply u z).symm

theorem en_lapT {W : Window} (hW : ZBAdmissible W) (u : Test W) :
    greenCov (points W) (lapT W u) (lapT W u) = ‖gd (up (zsT u))‖ ^ 2 := by
  have h1 : ‖rv W (lap (zsT u))‖ ^ 2 = greenCov (points W) (lap (zsT u)) (lap (zsT u)) :=
    norm_rv_sq hW _
  have h2 : rv W (lap (zsT u)) = gd (up (zsT u)) := rv_lap hW (zsT u)
  rw [← h2, h1, lap_zsT]

theorem gd_tendsto {W : Window} (hW : ZBAdmissible W) {u : ℕ → Test W} {v : Test W}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i => gd (up (zsT (u i)))) atTop (𝓝 (gd (up (zsT v)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun i => lapT W (u i - v)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => u i - v) atTop (𝓝 0) := by
      simpa using h.sub (tendsto_const_nhds (x := v))
    have h3 := ((lapT W).continuous.tendsto 0).comp h2
    rw [_root_.map_zero] at h3
    exact h3
  have h3 := N27_1Fin.tendsto_cov_top hW h1
  have h4 : ∀ i, greenCov (points W) (lapT W (u i - v)) (lapT W (u i - v)) =
      ‖gd (up (zsT (u i))) - gd (up (zsT v))‖ ^ 2 := fun i => by
    rw [en_lapT hW, ← map_sub]; rfl
  simp only [h4] at h3
  have h5 := (Real.continuous_sqrt.tendsto _).comp h3
  rw [Real.sqrt_zero] at h5
  exact h5.congr fun i => Real.sqrt_sq (norm_nonneg _)

abbrev DirIx := Finset ℕ × (ℕ × ℕ)

def ix : ℕ → DirIx := (exists_surjective_nat DirIx).choose
theorem ix_surj : Function.Surjective ix := (exists_surjective_nat DirIx).choose_spec

/-- The `k`-th direction. -/
def dir (k : ℕ) : zsSub ((⊤ : Window) : Set ℂ) := zsT (lgen ⊤ (ix k))

theorem dir_dense {W : Window} (hW : ZBAdmissible W) (φ : PlaneTest) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, tsupport (dir k).1 ⊆ points W ∧ ‖rv W φ - gd (dir k)‖ < ε := by
  obtain ⟨f, hf⟩ := exists_seq_rg (rv_mem W φ)
  obtain ⟨n, hn⟩ := (hf.eventually (Metric.ball_mem_nhds _ hε)).exists
  let v : Test W := ⟨(f n).1, (f n).2.1, (f n).2.2.1, (f n).2.2.2⟩
  obtain ⟨t, h1, h2⟩ := N4_7Inv.exists_cover v.hasCompactSupport.isCompact W.isOpen v.tsupport_subset
  set B : Window := N4_7Inv.bW t ⊓ ⊤ with hB
  have hBW : B ≤ W := fun z hz => h2 hz.1
  let v' : Test B := ⟨v, v.contDiff, v.hasCompactSupport, fun z hz => ⟨h1 hz, trivial⟩⟩
  have e : testIncl B W v' = v := TestFunction.ext fun z => congrFun (coe_testIncl hBW v') z
  obtain ⟨j, hj⟩ := N27_1Fin.exists_seq_test v'
  have h3 : Tendsto (fun i => testIncl B W (distGen B (j i))) atTop (𝓝 v) := by
    rw [← e]; exact ((testIncl B W).continuous.tendsto v').comp hj
  have h4 := gd_tendsto hW h3
  have h5 : gd (up (zsT v)) = gd (up (f n)) := rfl
  rw [h5] at h4
  obtain ⟨i, hi⟩ := (h4.eventually (Metric.isOpen_ball.mem_nhds hn)).exists
  obtain ⟨k, hk⟩ := ix_surj (t, j i)
  have h6 : (dir k).1 = testIncl B W (distGen B (j i)) := by
    show (lgen ⊤ (ix k) : ℂ → ℝ) = _
    rw [hk, coe_testIncl hBW]
    exact coe_testIncl inf_le_right _
  refine ⟨k, ?_, ?_⟩
  · rw [h6]; exact (testIncl B W (distGen B (j i))).tsupport_subset
  · have h7 : dir k = up (zsT (testIncl B W (distGen B (j i)))) := Subtype.ext h6
    rw [h7, ← dist_eq_norm, dist_comm]
    exact hi

/-- The squared distance of a direction from the projection of a test. -/
def gap (W : Window) (φ : PlaneTest) (k : ℕ) : ℝ :=
  greenCov (points W) φ φ - 2 * (∫ z, φ z * (dir k).1 z) + gradEnergy (dir k).1

theorem inner_rv_dir {W : Window} (hW : ZBAdmissible W) (φ : PlaneTest) {θ : zsSub ((⊤ : Window) : Set ℂ)}
    (hk : tsupport θ.1 ⊆ points W) : ⟪rv W φ, gd θ⟫_ℝ = ∫ z, φ z * θ.1 z :=
  inner_rv_gd hW φ (⟨θ.1, θ.2.1, θ.2.2.1, hk⟩ : zsSub (W : Set ℂ))

theorem gap_eq {W : Window} (hW : ZBAdmissible W) (φ : PlaneTest) {k : ℕ}
    (hk : tsupport (dir k).1 ⊆ points W) : gap W φ k = ‖rv W φ - gd (dir k)‖ ^ 2 := by
  have h1 : ‖rv W φ‖ ^ 2 = greenCov (points W) φ φ := norm_rv_sq hW φ
  rw [norm_sub_sq_real, h1, inner_rv_dir hW φ hk, norm_gd_sq]; rfl

def Near (φ : PlaneTest) (n : ℕ) (W : Window) (k : ℕ) : Prop :=
  tsupport (dir k).1 ⊆ points W ∧ gap W φ k < (1 / 4 : ℝ) ^ n

theorem exists_near {W : Window} (hW : ZBAdmissible W) (φ : PlaneTest) (n : ℕ) :
    ∃ k, Near φ n W k := by
  obtain ⟨k, h1, h2⟩ := dir_dense hW φ (ε := (1 / 2 : ℝ) ^ n) (by positivity)
  refine ⟨k, h1, ?_⟩
  rw [gap_eq hW φ h1]
  calc ‖rv W φ - gd (dir k)‖ ^ 2 < ((1 / 2 : ℝ) ^ n) ^ 2 := by gcongr
    _ = (1 / 4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem meas_supp (k : ℕ) : MeasurableSet {W : Window | tsupport (dir k).1 ⊆ points W} :=
  P211.meas_sub_window (dir k).2.2.1.isCompact

theorem meas_green (φ : PlaneTest) : Measurable fun W : Window => greenCov (points W) φ φ :=
  N21_2Fin.measurable_greenCov_open (fun W => W.isOpen) (fun _ hK => P211.meas_sub_window hK) φ φ

theorem meas_near (φ : PlaneTest) (n k : ℕ) : MeasurableSet {W : Window | Near φ n W k} :=
  (meas_supp k).inter (measurableSet_lt (((meas_green φ).sub_const _).add_const _) measurable_const)

theorem sel_ex (φ : PlaneTest) (n : ℕ) (W : Window) : ∃ k, Near φ n W k ∨ ¬ ∃ j, Near φ n W j := by
  by_cases h : ∃ j, Near φ n W j
  · exact h.imp fun _ => Or.inl
  · exact ⟨0, Or.inr h⟩

open scoped Classical in
/-- The first direction which is close to the projection of `φ`. -/
def sel (φ : PlaneTest) (n : ℕ) (W : Window) : ℕ := Nat.find (sel_ex φ n W)

theorem sel_near {W : Window} (hW : ZBAdmissible W) (φ : PlaneTest) (n : ℕ) :
    Near φ n W (sel φ n W) := by
  classical
  exact (Nat.find_spec (sel_ex φ n W)).resolve_right fun h => h (exists_near hW φ n)

theorem measurable_sel (φ : PlaneTest) (n : ℕ) : Measurable (sel φ n) := by
  classical
  refine measurable_find (sel_ex φ n) fun k => ?_
  have h : MeasurableSet {W : Window | ∃ j, Near φ n W j} := by
    have e : {W : Window | ∃ j, Near φ n W j} = ⋃ j, {W | Near φ n W j} := by ext; simp
    rw [e]; exact MeasurableSet.iUnion fun j => meas_near φ n j
  exact (meas_near φ n k).union h.compl

theorem sel_dist {W : Window} (hW : ZBAdmissible W) (φ : PlaneTest) (n : ℕ) :
    tsupport (dir (sel φ n W)).1 ⊆ points W ∧ ‖rv W φ - gd (dir (sel φ n W))‖ < (1 / 2 : ℝ) ^ n := by
  obtain ⟨h1, h2⟩ := sel_near hW φ n
  refine ⟨h1, ?_⟩
  rw [gap_eq hW φ h1] at h2
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (h2.trans_eq ?_)
  rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num

end CriticalFK.P1208
