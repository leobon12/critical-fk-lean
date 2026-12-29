import CriticalFK.S41Defs
import MoT.S03J1B
import MoT.S04L6F
import MoT.S11PC
import MoT.S04C3B
import MoT.S34J1B

/-! P291, part 3: shifts of the lateral field. For a test `ρ` on `ℍ` the potential `pote ρ` is bounded, continuous on the closed
half-plane, and adding it to a bead gives an absolutely continuous law. Countably many potentials separate the points of the
closed half-plane without 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41

/-- The potential of a test under the kernel of the lateral field. -/
def pote (ρ : HTest) : ℂ → ℝ := S03F1.potT latH ρ

theorem test_low (ρ : HTest) : ∃ δ > 0, ∃ R > δ, ∀ w, ρ w ≠ 0 → δ ≤ ‖w‖ ∧ ‖w‖ ≤ R := by
  have hK : IsCompact (tsupport ρ) := ρ.hasCompactSupport
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have h0 : (0 : ℂ) ∉ tsupport ρ := fun h => by
    have : (0 : ℂ) ∈ points hWin := ρ.tsupport_subset h
    exact S03S2.half_nz this rfl
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 (isClosed_tsupport ρ).isOpen_compl 0 h0
  refine ⟨δ, hδ, max R (δ + 1), by simp, fun w hw => ?_⟩
  have hm : w ∈ tsupport ρ := subset_tsupport _ hw
  refine ⟨?_, (hR w hm).trans (le_max_left _ _)⟩
  by_contra h
  exact hd (mem_ball_zero_iff.2 (not_le.1 h)) hm

/-- The logarithm cut off near 0. -/
theorem lm_eq (ρ : HTest) {δ : ℝ} (hd : ∀ w, ρ w ≠ 0 → δ ≤ ‖w‖) (z w : ℂ) :
    Real.log (max ‖z‖ ‖w‖) * ρ w = Real.log (max (max ‖z‖ ‖w‖) δ) * ρ w := by
  by_cases h : ρ w = 0
  · simp [h]
  · rw [max_eq_left ((hd w h).trans (le_max_right _ _))]

theorem lm_cont (ρ : HTest) {δ : ℝ} (h0 : 0 < δ) : Continuous fun p : ℂ × ℂ => Real.log (max (max ‖p.1‖ ‖p.2‖) δ) * ρ p.2 := by
  refine Continuous.mul (Continuous.log (by fun_prop) fun p => (h0.trans_le (le_max_right _ _)).ne') (ρ.continuous.comp continuous_snd)

theorem lm_int (ρ : HTest) (z : ℂ) : Integrable fun w => Real.log (max ‖z‖ ‖w‖) * ρ w := by
  obtain ⟨δ, h0, R, -, hd⟩ := test_low ρ
  simp only [lm_eq ρ (fun w hw => (hd w hw).1)]
  exact Continuous.integrable_of_hasCompactSupport ((lm_cont ρ h0).comp (by fun_prop : Continuous fun w : ℂ => (z, w)))
    ρ.hasCompactSupport.mul_left

theorem int_latH (ρ : HTest) (z : ℂ) : Integrable fun w => latH z w * ρ w := by
  refine ((S03J1.int_kerH ρ z).add ((lm_int ρ z).const_mul 2)).congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply, latH, S03F1.kerH]; ring

theorem pote_eq (ρ : HTest) (z : ℂ) : pote ρ z = S03F1.potT S03F1.kerH ρ z + 2 * ∫ w, Real.log (max ‖z‖ ‖w‖) * ρ w := by
  unfold pote S03F1.potT
  rw [← integral_const_mul, ← integral_add (S03J1.int_kerH ρ z) ((lm_int ρ z).const_mul 2)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [latH, S03F1.kerH]; ring

theorem pote_cont (ρ : HTest) : Continuous (pote ρ) := by
  rw [show pote ρ = _ from funext (pote_eq ρ)]
  refine (S11P.potT_smooth ρ).continuous.add (continuous_const.mul ?_)
  obtain ⟨δ, h0, R, -, hd⟩ := test_low ρ
  simp only [lm_eq ρ (fun w hw => (hd w hw).1)]
  have e : ∀ z : ℂ, ∫ w, Real.log (max (max ‖z‖ ‖w‖) δ) * ρ w = ∫ w in tsupport ρ, Real.log (max (max ‖z‖ ‖w‖) δ) * ρ w := fun z =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]).symm
  simp only [e]
  exact continuous_parametric_integral_of_continuous (lm_cont ρ h0) ρ.hasCompactSupport

theorem pote_add (ρ ρ' : HTest) (z : ℂ) : pote (ρ + ρ') z = pote ρ z + pote ρ' z := by
  unfold pote S03F1.potT
  rw [← integral_add (int_latH ρ z) (int_latH ρ' z)]
  exact integral_congr_ae (Eventually.of_forall fun w => mul_add _ _ _)

theorem pote_zero (z : ℂ) : pote 0 z = 0 := by
  unfold pote S03F1.potT
  simp

theorem lat_far {z w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hR : 0 < R) (hz : 2 * R ≤ ‖z‖) : |latH z w| ≤ 2 * Real.log 2 := by
  have hz0 : 0 < ‖z‖ := by linarith
  have key : ∀ v : ℂ, ‖v‖ ≤ R → |Real.log ‖z - v‖ - Real.log ‖z‖| ≤ Real.log 2 := fun v hv => by
    have h1 : ‖z‖ - ‖v‖ ≤ ‖z - v‖ := norm_sub_norm_le z v
    have h2 : ‖z - v‖ ≤ ‖z‖ + ‖v‖ := norm_sub_le z v
    have h3 : 0 < ‖z - v‖ := by linarith
    rw [← Real.log_div h3.ne' hz0.ne']
    have h4 : 2⁻¹ ≤ ‖z - v‖ / ‖z‖ := by rw [le_div_iff₀ hz0]; linarith
    have h5 : ‖z - v‖ / ‖z‖ ≤ 2 := by rw [div_le_iff₀ hz0]; linarith
    refine abs_le.2 ⟨?_, Real.log_le_log (by positivity) h5⟩
    rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) h4
  have h1 := abs_le.1 (key w hw)
  have h2 := abs_le.1 (key (star w) (by rwa [norm_star]))
  have e : max ‖z‖ ‖w‖ = ‖z‖ := max_eq_left (by linarith)
  unfold latH
  rw [e]
  exact abs_le.2 ⟨by linarith [h1.2, h2.2], by linarith [h1.1, h2.1]⟩

theorem pote_bdd (ρ : HTest) : ∃ C, ∀ z, |pote ρ z| ≤ C := by
  obtain ⟨δ, h0, R, hR, hd⟩ := test_low ρ
  have hR0 : 0 < R := h0.trans hR
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).exists_bound_of_continuousOn (pote_cont ρ).continuousOn
  refine ⟨max C (∫ w, 2 * Real.log 2 * |ρ w|), fun z => ?_⟩
  rcases le_total ‖z‖ (2 * R) with h | h
  · exact (hC z (mem_closedBall_zero_iff.2 h)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    unfold pote S03F1.potT
    refine (abs_integral_le_integral_abs).trans (integral_mono (int_latH ρ z).abs
      (((ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).abs).const_mul _) fun w => ?_)
    simp only [abs_mul]
    by_cases hw : ρ w = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_right (lat_far (hd w hw).2 hR0 h) (abs_nonneg _)

/-! ## The shift -/

theorem lat_shift (ρ : HTest) : (gaussField hWin latH).map (fun Y => Y + regular hWin (pote ρ)) ≪ gaussField hWin latH := by
  have hg : S03F1.IsGauss hWin latH (gaussField hWin latH) id := S03F1.isGauss_id.2 S04L6.gauss_latH
  have hK := S03J1.ker_latH hWin
  have hG := S03F1.isGauss_iff_gau.1 hg
  have hC := (S03F4.cg_of_gauss hg).1
  have hX : S03F4.IsDir ⊤ (gaussField hWin latH) id (pote ρ) fun Y => Y ρ :=
    ⟨hC.aem ρ, ⟨fun _ => ρ, fun _ => trivial, by simp⟩, fun φ _ => by
      have h1 := hG.mul hK (φ := ρ) (ψ := φ) trivial trivial
      rw [S03F1.pair_symm hK, ← S03F1.integral_potT] at h1
      refine h1.trans (integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _))⟩
  have h := S03F4.law_field hC ((pote_cont ρ).locallyIntegrable.locallyIntegrableOn _) hX
  rw [show (fun Y : HField => Y + regular hWin (pote ρ)) = fun Y => id Y + regular hWin (pote ρ) from rfl, ← h, Measure.map_id]
  exact S03F4.tilt_ac _ _

theorem measurable_reg (u : ℂ → ℝ) : Measurable fun h : HField => h + regular hWin u := Lib.N25_2.measurable_add_fld _

/-- **Adding a potential to a bead** keeps null sets null. -/
theorem bead_shift (W : ℝ) (ρ : HTest) {A : Set HField} (hA : beadLaw 2 W A = 0) :
    beadLaw 2 W {h | h + regular hWin (pote ρ) ∈ A} = 0 := by
  obtain ⟨B, hAB, hB, hB0⟩ := exists_measurable_superset_of_null hA
  refine measure_mono_null (t := (fun h : HField => h + regular hWin (pote ρ)) ⁻¹' B) (fun h hh => hAB hh) ?_
  have m := aemeasurable_beadOf 2 W
  set c := wedgeDrift 2 W
  unfold beadLaw at hB0 ⊢
  rw [Measure.map_apply_of_aemeasurable m (measurable_reg _ hB)]
  rw [Measure.map_apply_of_aemeasurable m hB] at hB0
  let T : Noise × ℝ → Noise × ℝ := fun p => ((p.1.1, p.1.2 + regular hWin (pote ρ)), p.2)
  have hT : Measurable T := ((measurable_fst.fst).prodMk ((measurable_reg _).comp measurable_fst.snd)).prodMk measurable_snd
  have e : beadOf 2 c 2 ⁻¹' ((fun h : HField => h + regular hWin (pote ρ)) ⁻¹' B) = T ⁻¹' (beadOf 2 c 2 ⁻¹' B) := by
    ext p
    have : beadOf 2 c 2 p + regular hWin (pote ρ) = beadOf 2 c 2 (T p) := by
      show p.1.2 + _ + _ = p.1.2 + _ + _
      exact add_right_comm _ _ _
    simp only [mem_preimage, this]
  rw [e]
  have q : Measure.QuasiMeasurePreserving T (noise.prod (heightLaw c)) (noise.prod (heightLaw c)) := by
    have q1 : Measure.QuasiMeasurePreserving (fun p : Noise => (p.1, p.2 + regular hWin (pote ρ))) noise noise := by
      unfold noise S04.stripNoiseLaw
      exact S34J1.quasi_prod (Measure.QuasiMeasurePreserving.id _) ⟨measurable_reg _, lat_shift ρ⟩
    exact S34J1.quasi_prod q1 (Measure.QuasiMeasurePreserving.id _)
  exact q.preimage_null hB0

end CriticalFK.P291
