import CriticalFK.P463Loops
import CriticalFK.P466Ae
import CriticalFK.P464Clock
import CriticalFK.P464Same
import CriticalFK.P431Coupling

/-! P464, `Q13_grid`, 32: the field of the disk from the field of the chart (`chart_back`); almost every field is regular (`ae_Sd`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open S44 CriticalFK.P25
open P110 (Mo)

theorem mo_bij' {x y : ℂ} (hd : GoodMarks x y) : IsConformalBijection (Mo x (P101.mid x y)) (points hWin) (points dWin) := by
  have h := P463.mo_conf hd
  refine ⟨h.diff, ?_⟩
  rw [show points dWin = IGBlueprint.D from Metric.isOpen_ball.interior_eq]
  exact P110.mo_bij hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)

theorem shift_apply {U : Window} (k : Fld U) (b : ℝ) (θ : Test U) : shift k b θ = k θ + ∫ z, b * θ z := by
  show k θ + regular U (fun _ => b) θ = _
  rw [Lib.N25_2.regular_apply (P202.locInt_const b _)]

theorem chart_back {x y : ℂ} (hd : GoodMarks x y) (c : ℝ) (J : Fld dWin) : fU (mo_bij' hd) c (chordField c x y J) = J := by
  have hb := mo_bij' hd
  refine DFunLike.ext _ _ fun θ => ?_
  rw [fU_apply, P463.chord_eq c hd, P213.pullAdd_const hb, shift_apply, ← P463.pull_eq hb]
  have h5 : (P212.pull hb J) (tH hb θ) = J θ := (P212.pull_apply hb J _).trans (congrArg J (tH_eq hb θ))
  have h1 := mean_tH hb (D := H) QuantumZipper.isOpen_H subset_rfl (fun _ => c) θ
  have h2 : ∫ z in H, c * tH hb θ z = ∫ z, c * tH hb θ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => (congrArg (c * ·) ((tH hb θ).zero_on_compl hz)).trans (mul_zero c)
  have h3 : ∫ z in Mo x (P101.mid x y) '' H, c * θ z = ∫ z, c * θ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [show Mo x (P101.mid x y) '' H = points dWin from hb.2.image_eq] at hz
      exact (congrArg (c * ·) (θ.zero_on_compl hz)).trans (mul_zero c)
  have h4 : ∫ z, -c * tH hb θ z = - ∫ z, c * tH hb θ z := by rw [← integral_neg]; congr 1; ext z; ring
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h5 h4) rfl).trans ?_
  rw [← h2, ← h1, h3]; ring

theorem chart_law (h1 : Q13_transport) {x y : ℂ} (hd : GoodMarks x y) (c : ℝ) : zeroLaw.map (fU (mo_bij' hd) c) = levelLaw c := by
  obtain ⟨m, e⟩ := h1.2.1 c x y hd
  show (gffLaw hWin fun _ => 0).map _ = _
  rw [← e, Measure.map_map (measurable_fU _ c) m, show fU (mo_bij' hd) c ∘ chordField c x y = id from funext fun J => chart_back hd c J, Measure.map_id]

theorem line_chordal (h2 : Q13_trunk) : zeroLaw.map S44.line = chordal 4 w1 := h2.2.2.1.trans P431.trunk_law

theorem ae_whole_line (h2 : Q13_trunk) : ∀ᵐ h ∂zeroLaw, Whole w1 (S44.line h) := by
  have h := ae_whole w1_legal
  rw [← line_chordal h2] at h
  exact ae_of_ae_map h2.1.aemeasurable h

theorem ae_Sd (hC : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_dense) : ∀ᵐ h ∂zeroLaw, Sd h (crit h) := by
  filter_upwards [P465.ae_nice h2 h3, (crit_spec hC).2.2, ae_whole_line h2, h4] with h a b c d using ⟨a, b, c, d⟩

end CriticalFK.P464
