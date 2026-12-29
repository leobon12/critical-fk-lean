import CriticalFK.P38Period
import IGBlueprint.Lib.N35_1Invert
import IGBlueprint.Lib.N34_3_PlaneShift

/-! Scalar invariance of the whole-plane field modulo a positive period.
The inversion is read on the punctured plane, its natural chart domain.
There is no imaginary-geometry charge or sign in this pullback. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter IGBlueprint

namespace CriticalFK.P38
open IGBlueprint.Lib IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N22_1

def scalarInversion (r : ℝ) (h : WPField r) : ModField deletedPlane r :=
  h.inChart deletedPlane (fun z => z⁻¹) (fun _ => 0)

theorem wpField_scalar_inversion {r : ℝ} (hr : 0 < r) :
    Measurable (scalarInversion r) ∧
    (wpField r).map (scalarInversion r) =
      (wpField r).map (fun h => h.part deletedPlane) := by
  have hν : IsWPField (wpField r) := Classical.epsilon_spec (exists_isWPField hr)
  have := hν.1
  have hne : (points deletedPlane).Nonempty := by
    refine ⟨1, ?_⟩
    rw [N35_1.points_deletedPlane]
    simp
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨ρ, hρ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hne
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (points deletedPlane) := by
    rw [N35_1.points_deletedPlane]
    exact differentiableOn_inv
  have hi : InjOn (fun z : ℂ => z⁻¹) (points deletedPlane) := inv_injective.injOn
  have hm : MapsTo (fun z : ℂ => z⁻¹) (points deletedPlane) (points (⊤ : Window)) :=
    fun _ _ => trivial
  have hb : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points deletedPlane) := continuousOn_const
  have hred : Measurable (reduceField (U := deletedPlane) r) := fun _ h => h
  have hA : Measurable (scalarInversion r) :=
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
  have hL (h : WPField r) : (scalarInversion r h).character φ = h.character (P φ) := by
    unfold scalarInversion ModField.inChart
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
  · rw [if_pos h0, if_pos h0, N35_1.planeCov_invert e (P φ) (hme.trans h0)]
    · rw [show (e : ℂ → ℝ) = φ from funext hev, ← N35_1.points_deletedPlane]
      exact φ.tsupport_subset
    · intro a
      rw [hint a φ]
      exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hev])
  · rw [if_neg h0, if_neg h0]

theorem wpField_scalar_scale {r : ℝ} (hr : 0 < r) (a : ℂ) (ha : a ≠ 0) :
    MeasurePreserving (fun h : WPField r => h.inChart ⊤ (fun z => a * z) (fun _ => 0))
      (wpField r) (wpField r) :=
  N24_4.scale_preserving ha 0 hr

theorem wpField_scalar_translation {r : ℝ} (hr : 0 < r) (b : ℂ) :
    MeasurePreserving (N34_3.moveRed r b) (wpField r) (wpField r) :=
  ⟨N34_3.measurable_moveRed hr b, N34_3.wpField_map_moveRed hr b⟩

theorem unsignedField_scalar_inversion :
    (wpField unsignedPeriod).map (scalarInversion unsignedPeriod) =
      (wpField unsignedPeriod).map (fun h => h.part deletedPlane) :=
  (wpField_scalar_inversion unsignedPeriod_pos).2

#print axioms wpField_scalar_inversion
#print axioms wpField_scalar_scale
#print axioms wpField_scalar_translation

end CriticalFK.P38
