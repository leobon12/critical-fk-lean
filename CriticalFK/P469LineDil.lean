import CriticalFK.P469Gauge
import IGBlueprint.Lib.N5_3GraphDilation
import IGBlueprint.Lib.N5_3PocketFieldDilation
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N15_6
import MoT.S13R1E

/-! Dilation covariance of the actual level-line version, including an
independent measurable random dilation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

theorem zero_word : (Word.adjacent (-1) (-1)).field 4 = gffLaw hWin (fun _ => 0) := by
  apply Lib.N15_6.gffLaw_congr
  intro z hz
  have h := Lib.N9_5Fin.mean_adj 4 (-1) (-1) hz
  simpa [Lib.N9_5Fin.two] using h

theorem measurable_line : Measurable line :=
  (Classical.epsilon_spec (Lib.N4_1Stage.exists_fieldGraph (show (0 : ℝ) < 4 by norm_num)
    (Lib.N3_2.ordered_adj (-1) (-1)))).1

theorem ae_line_dil {a : ℝ} (ha : 0 < a) :
    ∀ᵐ h ∂gffLaw hWin (fun _ => 0),
      line (chg 0 hWin (mulChart a) h) =
        (line h).map (S16RB.mul ((a : ℂ)⁻¹)) := by
  have H := Lib.N5_3.graphPath_dilation (show (0 : ℝ) < 4 by norm_num)
    (Lib.N3_2.ordered_adj (-1) (-1)) (inv_pos.2 ha)
  rw [zero_word] at H
  filter_upwards [H] with h hh
  rw [chg_zero]
  change graphPath 4 (Word.adjacent (-1) (-1))
    (pullAdd hWin (fun z => (a : ℂ) * z) (fun _ => 0) h) =
      (graphPath 4 (Word.adjacent (-1) (-1)) h).map
        (atInfinity (fun z => (a : ℂ)⁻¹ * z))
  simpa only [Lib.N11_4Rdm2.wdil_adj, Lib.N5_3.dilField_eq_pullAdd,
    inv_inv, dilation, Complex.ofReal_inv] using hh

theorem measurable_dilDuo_radius {r : HField → ℝ} (hr : Measurable r)
    (hp : ∀ h, 0 < r h) : Measurable fun x : Duo => dilDuo (r x.1) x := by
  have hm := measurable_dilDuo.comp
    (measurable_id.prodMk (Real.measurable_log.comp (hr.comp measurable_fst)))
  simpa only [Function.comp_def, id_eq, Real.exp_log (hp _)] using hm

theorem zeroLaw_probability : IsProbabilityMeasure (gffLaw hWin (fun _ => 0)) := by
  rw [← zero_word]
  exact Lib.N7_3Base.isProbabilityMeasure_word_field (by norm_num) _

theorem measurableSet_line_dil {r : HField → ℝ} (hr : Measurable r)
    (hp : ∀ h, 0 < r h) : MeasurableSet {x : Duo | line (dilDuo (r x.1) x).2 =
      (line x.2).map (S16RB.mul ((r x.1 : ℂ)⁻¹))} := by
  apply measurableSet_eq_fun (measurable_line.comp (measurable_dilDuo_radius hr hp).snd)
  have hi : Measurable (fun x : Duo => (⟨(r x.1)⁻¹, inv_pos.2 (hp x.1)⟩ : Ioi (0 : ℝ))) :=
    ((hr.comp measurable_fst).inv).subtype_mk
  simpa only [Function.comp_def, S16RB.mul, Complex.ofReal_inv] using S13R1.measurable_dil_joint.comp
    (hi.prodMk (measurable_line.comp measurable_snd))

theorem ae_line_random_dil {μ : Measure HField} [SFinite μ]
    {r : HField → ℝ} (hr : Measurable r) (hp : ∀ h, 0 < r h) :
    ∀ᵐ x ∂μ.prod (gffLaw hWin (fun _ => 0)),
      line (dilDuo (r x.1) x).2 =
        (line x.2).map (S16RB.mul ((r x.1 : ℂ)⁻¹)) := by
  let : IsProbabilityMeasure (gffLaw hWin (fun _ => 0)) := zeroLaw_probability
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_line_dil hr hp)).2
  apply ae_of_all
  intro h
  change ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0),
    line (chg 0 hWin (mulChart (r h)) ψ) =
      (line ψ).map (S16RB.mul ((r h : ℂ)⁻¹))
  exact ae_line_dil (hp h)

end CriticalFK.P469

#print axioms CriticalFK.P469.ae_line_random_dil
