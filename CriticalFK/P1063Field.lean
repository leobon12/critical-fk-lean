import CriticalFK.P1018Defs
import CriticalFK.P38Inversion

/-! The auxiliary field read in the punctured chart of an affine map or of the
inversion: the reading is measurable and has the law of the restriction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter IGBlueprint
namespace CriticalFK.P1063
open S10 P1018 IGBlueprint.Lib IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N22_1

/-- Covariance of a zero-mass test pushed by an affine map. -/
theorem planeCov_affine {c b : ℂ} (hc : c ≠ 0) (φ ψ : Test ⊤) (h0 : (∫ z, φ z) = 0)
    (hpush : ∀ a : ℂ → ℝ, (∫ y, a y * ψ y) = ∫ z, a (c * (z - b)) * φ z) :
    planeCov ψ ψ = planeCov φ φ := by
  have he (α : Test ⊤) : planeCov α α = ∫ z, (∫ w, -Real.log ‖z-w‖ * α w) * α z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_right_comm _ _ _)
  have hφi : Integrable (fun w => φ w) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hin (z : ℂ) : (∫ w, -Real.log ‖c * (z - b) - w‖ * ψ w) =
      ∫ w, -Real.log ‖z-w‖ * φ w := by
    rw [hpush]
    have hF := N35_1.integrable_log_test φ φ.continuous φ.hasCompactSupport z
    have e : (∫ w, -Real.log ‖c * (z - b) - c * (w - b)‖ * φ w) =
        ∫ w, -Real.log ‖z-w‖ * φ w - Real.log ‖c‖ * φ w := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne volume z] with w hw
      rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 hc) (norm_ne_zero_iff.2 (sub_ne_zero.2 hw.symm))]
      ring
    rw [e, integral_sub hF (hφi.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]
  rw [he, he, hpush]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [hin])

def affineRead (r : ℝ) (c b : ℂ) (h : WPField r) : ModField deletedPlane r :=
  h.inChart deletedPlane (fun z => c * (z - b)) (fun _ => 0)

theorem wpField_affineRead {r : ℝ} (hr : 0 < r) {c : ℂ} (hc0 : c ≠ 0) (b : ℂ) :
    Measurable (affineRead r c b) ∧
    (wpField r).map (affineRead r c b) =
      (wpField r).map (fun h => h.part deletedPlane) := by
  have hν : IsWPField (wpField r) := Classical.epsilon_spec (exists_isWPField hr)
  have := hν.1
  have hne : (points deletedPlane).Nonempty := by
    refine ⟨1, ?_⟩
    rw [N35_1.points_deletedPlane]
    simp
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨ρ, hρ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hne
  have hd : DifferentiableOn ℂ (fun z : ℂ => c * (z - b)) (points deletedPlane) :=
    ((differentiable_id.sub_const b).const_mul c).differentiableOn
  have hi : InjOn (fun z : ℂ => c * (z - b)) (points deletedPlane) := fun x _ y _ h =>
    sub_left_injective (mul_left_cancel₀ hc0 h)
  have hm : MapsTo (fun z : ℂ => c * (z - b)) (points deletedPlane) (points (⊤ : Window)) :=
    fun _ _ => trivial
  have hb : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points deletedPlane) := continuousOn_const
  have hred : Measurable (reduceField (U := deletedPlane) r) := fun _ h => h
  have hA : Measurable (affineRead r c b) :=
    hred.comp ((N25_6.measurable_pullAdd_window hd hi hm hb).comp (measurable_rep hr))
  have hB : Measurable (fun h : WPField r => h.part deletedPlane) :=
    measurable_mod_part hr le_top htop
  refine ⟨hA, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := wpField r) hA.aemeasurable).2 hν.1
  have := (Measure.isProbabilityMeasure_map_iff (μ := wpField r) hB.aemeasurable).2 hν.1
  apply modField_unique_of_characters hr hρ
  intro φ hφ
  obtain ⟨P, hs, happ, hint, _⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  have hc : Measurable (fun x : ModField deletedPlane r => x.character φ) :=
    measurable_character_window hr hρ
  rw [integral_map hA.aemeasurable hc.aestronglyMeasurable,
    integral_map hB.aemeasurable hc.aestronglyMeasurable]
  let e : Test (⊤ : Window) := asTest ⊤ φ
  have hev : ∀ z, e z = φ z :=
    fun z => N4_7.asTest_apply (le_top : deletedPlane ≤ ⊤) φ z
  have hme : mass e = mass φ := integral_congr_ae (Eventually.of_forall hev)
  have hmP : mass (P φ) = mass φ := by
    simpa only [one_mul, mass] using hint (fun _ => 1) φ
  have hL (h : WPField r) : (affineRead r c b h).character φ = h.character (P φ) := by
    unfold affineRead ModField.inChart
    rw [character_reduce_window hr hρ hφ, happ]
    simp only [zero_mul, integral_zero, add_zero, ModField.character]
  have hR (h : WPField r) : (h.part deletedPlane).character φ = h.character e := by
    unfold ModField.part
    rw [character_reduce_window hr hρ hφ]
    unfold ModField.character
    rw [N4_7.restrictField_apply (le_top : deletedPlane ≤ ⊤)]
  simp_rw [hL, hR]
  have hrP : resonant r (P φ) := by simpa only [resonant, hmP] using hφ
  have hre : resonant r e := by simpa only [resonant, hme] using hφ
  rw [hν.2 _ hrP, hν.2 _ hre, hmP, hme]
  by_cases h0 : mass φ = 0
  · rw [ite_eq_left h0, ite_eq_left h0, planeCov_affine hc0 e (P φ) (hme.trans h0)]
    intro a
    rw [hint a φ]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hev])
  · rw [ite_eq_right h0, ite_eq_right h0]

theorem measurable_chartPart : Measurable chartPart := P203.measurable_localField deletedPlane

theorem measurable_chartTransport (g : Generator) : Measurable (chartTransport g) := by
  cases g with
  | affine a b ha => exact (wpField_affineRead commonPeriod_pos (inv_ne_zero ha) b).1
  | inversion => exact (P38.wpField_scalar_inversion commonPeriod_pos).1

theorem map_chartTransport (g : Generator) : auxiliaryLaw.map (chartTransport g) = chartLaw := by
  cases g with
  | affine a b ha => exact (wpField_affineRead commonPeriod_pos (inv_ne_zero ha) b).2
  | inversion => exact (P38.wpField_scalar_inversion commonPeriod_pos).2

end CriticalFK.P1063
