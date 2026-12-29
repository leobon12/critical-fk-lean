import CriticalFK.P1209Nested

/-! P1249: near the pole of the chart the loss of the punctured intersection against
the side is bounded. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H zeroGFFTestCov)
open InteractingSLE InteractingSLE.GFF InteractingSLE.LocalSets InteractingSLE.Sec6
namespace CriticalFK.P1249
open P1209
open P1183 (punct)
open P25 hiding side_bound
open P1187 (up)

/-- A disc as a cell. -/
theorem ball_cell (b : ℂ) {r : ℝ} (hr : 0 < r) :
    Cell (ball b r) b (fun y => (y - b) / r) (fun x => r * x + b) where
  isOpen := isOpen_ball
  dφ := by fun_prop
  mφ := fun y hy => by
    rw [mem_ball_iff_norm] at hy
    simp only [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).2 hy
  df := by fun_prop
  mf := fun x hx => by
    rw [mem_ball_zero_iff] at hx
    simp only [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    nlinarith
  left := fun x _ => by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp; ring
  right := fun x _ => by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp; ring
  zero := by simp

/-- The bound of the loss. -/
def lossB (n : ℕ) (r : ℝ) : ℝ := Real.log (4 * n) - Real.log (r / 2)

theorem loss_le {n : ℕ} {A O : Window} (hA : A ≤ dsk n) (hO : O ≤ A) {r : ℝ} (hr : 0 < r)
    (hb : ball 0 r ⊆ points O) {y : ℂ} (hy : ‖y - lft n‖ < r / 2) {δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < r / 2) (hF : Fr (2 * δ) (up (lft n) (punct O)) y) :
    rd δ hδ (up (lft n) A) (up (lft n) (punct O)) y ≤ lossB n r := by
  set b := lft n with hbd
  have hdisk : ball (0 : ℂ) r ⊆ ball 0 n := fun z hz => hA (hO (hb hz))
  have hlift : ∀ z : ℂ, ‖z - b‖ < n → z ∈ H := fun z hz => by
    have h2 := (abs_lt.1 ((Complex.abs_im_le_norm (z - b)).trans_lt hz)).1
    rw [hbd, lft] at h2
    show 0 < z.im
    simp at h2; linarith
  have hVn : ∀ z ∈ ball b r, ‖z - b‖ < n := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    have : z - b ∈ ball (0 : ℂ) n := hdisk (by simpa using hz)
    simpa using this
  have hVH : ball b r ⊆ H := fun z hz => hlift z (hVn z hz)
  have hyV : y ∈ ball b r := by rw [mem_ball_iff_norm]; linarith
  have hc : closedBall y δ ⊆ ball b r := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_iff_norm]
    have := norm_add_le (z - y) (y - b)
    rw [sub_add_sub_cancel] at this; linarith
  have hi : δ < y.im := by have := hF.1; linarith
  have adm : LQGMetric.ZBAdmissible upperHalfPlaneOpens :=
    LQGMetric.zbAdmissible_of_subset_H subset_rfl
  set χ : LQGMetric.TestOn upperHalfPlaneOpens := bumpTestH δ hδ y with hχ
  have hχc : ⇑χ = bumpFun y δ := coe_bumpTestH_of_lt hδ hi
  -- the side against the half-plane
  have h1 : covJ δ hδ (up b A) y y ≤ zeroGFFTestCov H χ χ :=
    (Lib.N30_5FinMkCov.green_mono (W := ⟨H \ up b A, (P1187.up_rel b A).2⟩)
      (W' := upperHalfPlaneOpens) adm (fun z hz => hz.1) χ).2
  -- the intersection against the disc
  have hbC : b ∈ up b (punct O) :=
    ⟨hVH (mem_ball_self hr), fun h => h.2 (by simp)⟩
  have hbs : b ∉ tsupport χ := fun h => by
    rw [hχc] at h
    exact (hF.sub hδ (tsupport_bumpFun_subset hδ h)).2 hbC
  have hoo : IsOpen (H \ up b O) := (P1187.up_rel b O).2
  have e2 : (H \ up b O) \ {b} = H \ up b (punct O) := by
    rw [P1187.compl_up, P1187.compl_up]
    ext z
    constructor
    · exact fun h => ⟨h.1.1, h.1.2, fun k => h.2 (sub_eq_zero.1 k)⟩
    · exact fun h => ⟨⟨h.1, h.2.1⟩, fun k => h.2.2 (sub_eq_zero.2 k)⟩
  have h2 : zeroGFFTestCov (ball b r) χ χ ≤ covJ δ hδ (up b (punct O)) y y := by
    have h3 := (Lib.N30_5FinMkCov.green_mono (W := ⟨ball b r, isOpen_ball⟩)
      (W' := ⟨H \ up b O, hoo⟩) (zbAdmissible_mono (D := upperHalfPlaneOpens)
        (fun z hz => hz.1) adm) (fun z hz => by
          show z ∈ H \ up b O
          rw [P1187.compl_up]
          exact ⟨hVH hz, hb (by simpa [dist_eq_norm] using hz)⟩) χ).2
    refine h3.trans_eq ?_
    have h4 := Lib.N21_2.greenCov_remove_point hoo b χ χ hbs hbs
    rw [e2] at h4
    exact h4
  have h5 : rd δ hδ (up b A) (up b (punct O)) y ≤ rcov (ball b r) δ y y := by
    unfold rd rcov
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [← hχc]
    exact sub_le_sub h1 h2
  have hcell := ball_cell b hr
  have h6 : rcov (ball b r) δ y y = Real.log (2 * y.im) -
      Real.log (cr (fun y => (y - b) / r) y) := by
    rw [rcov_cell hVH hcell subset_rfl (by simp) hδ hc hc, greenDiff_diag hVH hcell hyV]
  have h7 : r / 2 ≤ cr (fun y => (y - b) / r) y := by
    refine le_trans ?_ (hcell.cr_koebe hyV).1
    refine (le_infDist ⟨b + r, by simp [abs_of_pos hr]⟩).2 fun z hz => ?_
    rw [mem_compl_iff, mem_ball_iff_norm, not_lt] at hz
    rw [dist_eq_norm]
    have := norm_add_le (z - y) (y - b)
    rw [sub_add_sub_cancel, norm_sub_rev z y] at this; linarith
  have h8 : 2 * y.im ≤ 4 * n := by
    have h2 := (abs_lt.1 ((Complex.abs_im_le_norm (y - b)).trans_lt (hVn y hyV))).2
    rw [hbd, lft] at h2
    simp at h2; linarith
  have h9 := Real.log_le_log (by linarith [hVH hyV, hδ] : 0 < 2 * y.im) h8
  have h10 := Real.log_le_log (by positivity) h7
  rw [h6] at h5
  unfold lossB; linarith

end CriticalFK.P1249
