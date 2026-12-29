import CriticalFK.F03InverseUniform
import CriticalFK.F03ContractionInverse

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology

namespace CriticalFK.F03

/-- A root with the precise uniqueness neighborhood used in the statement ledger. -/
structure InverseRoot (z w : ℂ) : Prop where
  map_eq : deltaOfSigma w = z
  mem_ball : w ∈ ball (logarithmicCenter z) (‖logarithmicCenter z‖ / 2)
  mem_slit : w ∈ Complex.slitPlane
  plus_ne : complexJplus w ≠ 0
  deriv_ne : deriv deltaOfSigma w ≠ 0
  unique : ∀ v ∈ ball (logarithmicCenter z) (‖logarithmicCenter z‖ / 2),
    deltaOfSigma v = z → v = w

lemma inverseCenter_residual {z : ℂ} (hz : z ≠ 0) :
    (deltaOfSigma (inverseCenter z) - z) / ((radialLog z : ℂ)^2 / 4) =
      inverseCenter z * (deltaOfSigma (inverseCenter z) / z - 1) := by
  unfold inverseCenter
  field_simp

lemma logarithmicCenter_eventually_near (ε : ℝ) :
    ∀ᶠ z in sectorFilter ε,
      ‖logarithmicCenter z / inverseCenter z - 1‖ ≤ 1 / 8 := by
  have h := logarithmicCenter_ratio_tendsto.mono_left (sector_punctured_le ε)
  filter_upwards [h.eventually (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1/8))]
    with z hz
  exact le_of_lt (by simpa only [mem_ball, dist_eq_norm] using hz)

lemma inverseRoot_eventually_exists {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∀ᶠ z in sectorFilter ε, ∃ w, InverseRoot z w := by
  let κ := sectorConstant ε / 8
  have hk : 0 < κ := div_pos (sectorConstant_pos hε hεπ) (by norm_num)
  have hkupper : κ ≤ 1 / 8 := by dsimp [κ]; linarith [sectorConstant_le_one ε]
  have hres : ∀ᶠ z in sectorFilter ε,
      ‖deltaOfSigma (inverseCenter z) / z - 1‖ ≤ κ / 2 := by
    have h := delta_inverseCenter_ratio_tendsto.mono_left (sector_punctured_le ε)
    filter_upwards [h.eventually (ball_mem_nhds 1 (half_pos hk))] with z hz
    exact le_of_lt (by simpa only [mem_ball, dist_eq_norm] using hz)
  filter_upwards [self_mem_nhdsWithin, (radialLog_tendsto ε).eventually_gt_atTop 0,
    annulus_uniform_derivative ε, annulus_uniform_root_localization ε hk,
    logarithmicCenter_eventually_near ε, hres] with z hzs hL hd hloc hc he
  have hb := inverseCenter_ne_zero hzs.1 hL.ne'
  have hbn := norm_pos_iff.mpr hb
  have hbs := inverseCenter_sector hzs hL.ne'
  have hball (w : ℂ) (hw : w ∈ closedBall (inverseCenter z) (κ * ‖inverseCenter z‖)) :
      inverseAnnulus z w ∧ w ∈ Complex.slitPlane := by
    have hdist : ‖w - inverseCenter z‖ ≤ κ * ‖inverseCenter z‖ := by
      simpa only [mem_closedBall, dist_eq_norm] using hw
    refine ⟨relative_disk_annulus (hdist.trans ?_), sector_disk_slit hε hεπ hbs (hdist.trans ?_)⟩
    · nlinarith
    · dsimp [κ]
      nlinarith [sectorConstant_pos hε hεπ]
  have ha : (radialLog z : ℂ)^2 / 4 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')) (by norm_num)
  have hr : 0 < κ * ‖inverseCenter z‖ := mul_pos hk hbn
  obtain ⟨w, hw, hwe, hwu⟩ := inverse_in_disk ha hr
    (fun w hw => (hd w (hball w hw).1 (hball w hw).2).2.1)
    (fun w hw => (hd w (hball w hw).1 (hball w hw).2).2.2) (by
      rw [inverseCenter_residual hzs.1, norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left he hbn.le])
  have hwclosed := ball_subset_closedBall hw
  have hwa := (hball w hwclosed).1
  have hws := (hball w hwclosed).2
  have hwd := hd w hwa hws
  refine ⟨w, hwe, ?_, hws, hwd.1, ?_, ?_⟩
  · apply small_relative_disk_logarithmic_ball hb hc
    have hdist : ‖w - inverseCenter z‖ < κ * ‖inverseCenter z‖ := by
      simpa only [mem_ball, dist_eq_norm] using hw
    nlinarith
  · intro hzero
    have hh := hwd.2.2
    rw [hzero, zero_div, sub_zero, norm_one] at hh
    norm_num at hh
  · intro v hv hve
    apply hwu v _ hve
    have hva := logarithmic_ball_annulus hb hc hv
    simpa only [mem_closedBall, dist_eq_norm] using le_of_lt (hloc v hva hve)

/-- The globally chosen germ; uniqueness in the prescribed ball glues the sectors. -/
def singularInverse (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ w, InverseRoot z w then Classical.choose h else 0

lemma singularInverse_spec {z : ℂ} (h : ∃ w, InverseRoot z w) :
    InverseRoot z (singularInverse z) := by
  simp only [singularInverse, dite_eq_left h]
  exact Classical.choose_spec h

lemma singularInverse_eventually_spec {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∀ᶠ z in sectorFilter ε, InverseRoot z (singularInverse z) :=
  (inverseRoot_eventually_exists hε hεπ).mono fun _ h => singularInverse_spec h

end CriticalFK.F03
