import CriticalFK.P201Fill
import CriticalFK.P201TrLaw

/-! Prescriptions and the root identity do not require a bounded window. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N27_1Fin (norm_cis_one)
open scoped Classical
namespace CriticalFK.P1078
open S10 P201
variable {U : Window} {Sel : Set ℝ} {B : ℝ} {p : ℕ → Prop}

theorem measurable_variance {R : Type} [MeasurableSpace R]
    {W : R → Window} (hW : Measurable W) (φ : Test U) :
    Measurable fun r => gv (W r : Set ℂ) φ :=
  Lib.N21_2Fin.measurable_greenCov_open (fun r => (W r).isOpen)
    (fun _ hK => hW (MoT.S05M2.meas_sub hK)) φ φ

theorem stage_presc (hS : MeasurableSet Sel) (hB : 0 ≤ B) :
    Presc U B (SM U Sel B p) (SW U Sel p) where
  mz x := (meas_SM hS).comp measurable_prodMk_left
  bd := SM_abs hB
  le x := (SW_le x).trans (off_le _ _)
  mm φ := meas_int (meas_SM hS) φ
  mg φ := measurable_variance (meas_SW hS) φ

theorem layer_presc (hB : 0 ≤ B) :
    Presc U B (fun (a : Layer) z => clip B (layerMean U a z)) (off U) where
  mz a := clip_meas.comp (meas_lm measurable_const measurable_const measurable_id)
  bd a z := clip_abs hB _
  le a := off_le _ _
  mm φ := meas_int (f := fun q : Layer × ℂ => clip B (layerMean U q.1 q.2))
    (clip_meas.comp (meas_lm measurable_const measurable_fst measurable_snd)) φ
  mg φ := measurable_variance meas_offU φ

/-- A two-valued map reveals a regular layer. -/
theorem tv_reveals {c a b : ℝ} {F : Fld U → Layer}
    (h : TwoValuedMap U c a b F) : IsRev U (gffLaw U fun _ => c) {c - a, c + b} F := by
  obtain ⟨hF, hP, -, h3, h4⟩ := h
  have hm : Measurable fun h : Fld U => (h, F h) := measurable_id.prodMk hF
  have h5 := ae_of_ae_map hm.aemeasurable h3
  refine ⟨hF, ?_, ?_, fun C hC φ => ?_⟩
  · filter_upwards [h5] with h h6
    exact ⟨h6.1.1, h6.1.2.1, h6.2.1, h6.2.2.1⟩
  · filter_upwards [h5] with h h6 n hn
    exact h6.2.2.2 n hn
  · have h6 := h4 C hC φ
    have hb : MeasurableSet (Prod.snd ⁻¹' C : Set (Fld U × Layer)) := measurable_snd hC
    rw [setIntegral_map (f := fun x : Fld U × Layer => cis (x.1 φ)) hb
      (P201.cis_cont.measurable.comp ((meas_ev φ).comp measurable_fst)).aestronglyMeasurable
      hm.aemeasurable] at h6
    refine h6.trans ?_
    exact setIntegral_map (f := fun x : Fld U × Layer =>
      charGaussian (∫ z, layerMean U x.2 z * φ z) (gv (off U x.2 : Set ℂ) φ)) hb
      ((meas_rch φ).comp measurable_snd).aestronglyMeasurable hm.aemeasurable

end CriticalFK.P1078
