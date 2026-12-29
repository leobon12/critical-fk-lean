import CriticalFK.P38Inversion
import CriticalFK.P38CollectionAction

/-! Transfer from the actual unsigned whole-plane GFF law to a loop law.
The covariance and invariant input laws are proved. The measurable loop
readouts and their equivariance are explicit inputs, still to be constructed
from the two-valued sets; this is not an assertion of CLE existence. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3 IGBlueprint.Lib

def unsignedFieldLaw : ProbabilityMeasure (WPField unsignedPeriod) :=
  ⟨wpField unsignedPeriod,
    (Classical.epsilon_spec (N21_2.exists_isWPField unsignedPeriod_pos)).1⟩

def scaleField (a : ℂ) (h : WPField unsignedPeriod) : WPField unsignedPeriod :=
  h.inChart ⊤ (fun z => a * z) (fun _ => 0)

theorem affineSphere_scale_translate (a b : ℂ) (ha : a ≠ 0) :
    affineSphere a b ha =
      (affineSphere a 0 ha).trans (affineSphere 1 b one_ne_zero) := by
  ext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w => simp

theorem unsigned_loop_law_mobius
    (F : WPField unsignedPeriod → LoopCollection)
    (G : ModField deletedPlane unsignedPeriod → LoopCollection)
    (hF : Measurable F) (hG : Measurable G)
    (hscale : ∀ (a : ℂ) (ha : a ≠ 0),
      ∀ᵐ h ∂(wpField unsignedPeriod),
        mapCollection (affineSphere a 0 ha) (F h) = F (scaleField a⁻¹ h))
    (htranslate : ∀ b : ℂ, ∀ᵐ h ∂(wpField unsignedPeriod),
      mapCollection (affineSphere 1 b one_ne_zero) (F h) =
        F (N34_3.moveRed unsignedPeriod (-b) h))
    (hinvert : ∀ᵐ h ∂(wpField unsignedPeriod),
      mapCollection SphereTopology.invertHomeo (F h) =
        G (scalarInversion unsignedPeriod h))
    (hrecover : ∀ᵐ h ∂(wpField unsignedPeriod), G (h.part deletedPlane) = F h)
    (M : Mobius) :
    (unsignedFieldLaw.map F).map (mapCollection (mobiusHomeomorph M)) =
      unsignedFieldLaw.map F := by
  apply law_mobius_invariant_of_generators
  · intro a b ha
    rw [affineSphere_scale_translate]
    apply law_invariant_trans
    · have hp := wpField_scalar_scale unsignedPeriod_pos a⁻¹ (inv_ne_zero ha)
      apply map_law_invariant unsignedFieldLaw (scaleField a⁻¹) F
        (mapCollection (affineSphere a 0 ha)) hp.measurable hF
        (mapCollection_continuous _).measurable
      · apply Subtype.ext
        exact hp.map_eq
      · exact hscale a ha
    · have hp := wpField_scalar_translation unsignedPeriod_pos (-b)
      apply map_law_invariant unsignedFieldLaw (N34_3.moveRed unsignedPeriod (-b)) F
        (mapCollection (affineSphere 1 b one_ne_zero)) hp.measurable hF
        (mapCollection_continuous _).measurable
      · apply Subtype.ext
        exact hp.map_eq
      · exact htranslate b
  · have hpart : Measurable (fun h : WPField unsignedPeriod => h.part deletedPlane) :=
      N22_1.measurable_mod_part unsignedPeriod_pos le_top ⟨0, trivial⟩
    apply map_law_invariant_of_chart unsignedFieldLaw (scalarInversion unsignedPeriod)
      (fun h => h.part deletedPlane) F G (mapCollection SphereTopology.invertHomeo)
      (wpField_scalar_inversion unsignedPeriod_pos).1 hpart hF hG
      (mapCollection_continuous _).measurable
    · apply Subtype.ext
      exact unsignedField_scalar_inversion
    · exact hinvert
    · exact hrecover

/-- Identifying a candidate law with the equivariant field readout is the
remaining step when this assembly is applied to the selected sphere law. -/
theorem sphereLaw_mobius_of_readout
    (F : WPField unsignedPeriod → LoopCollection)
    (G : ModField deletedPlane unsignedPeriod → LoopCollection)
    (hF : Measurable F) (hG : Measurable G)
    (hscale : ∀ (a : ℂ) (ha : a ≠ 0), ∀ᵐ h ∂(wpField unsignedPeriod),
      mapCollection (affineSphere a 0 ha) (F h) = F (scaleField a⁻¹ h))
    (htranslate : ∀ b : ℂ, ∀ᵐ h ∂(wpField unsignedPeriod),
      mapCollection (affineSphere 1 b one_ne_zero) (F h) =
        F (N34_3.moveRed unsignedPeriod (-b) h))
    (hinvert : ∀ᵐ h ∂(wpField unsignedPeriod),
      mapCollection SphereTopology.invertHomeo (F h) = G (scalarInversion unsignedPeriod h))
    (hrecover : ∀ᵐ h ∂(wpField unsignedPeriod), G (h.part deletedPlane) = F h)
    (hlaw : sphereLaw = unsignedFieldLaw.map F) (M : Mobius) :
    sphereLaw.map (mapCollection (mobiusHomeomorph M)) = sphereLaw := by
  rw [hlaw]
  exact unsigned_loop_law_mobius F G hF hG hscale htranslate hinvert hrecover M

#print axioms unsignedFieldLaw
#print axioms unsigned_loop_law_mobius
#print axioms sphereLaw_mobius_of_readout

end CriticalFK.P38
