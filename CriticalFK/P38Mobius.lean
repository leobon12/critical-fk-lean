import CriticalFK.P38Defs
import IGBlueprint.Lib.SphereTopology
import Mathlib.Topology.Algebra.GroupWithZero

/-! The explicit rational action used by ST3 really is a sphere homeomorphism.
This proof uses affine maps and inversion and is independent of CLE. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P38
open ST3

def affineSphere (a b : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere :=
  ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).onePointCongr

@[simp] theorem affineSphere_infty (a b : ℂ) (ha : a ≠ 0) :
    affineSphere a b ha OnePoint.infty = OnePoint.infty := rfl

@[simp] theorem affineSphere_some (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affineSphere a b ha (OnePoint.some z) = OnePoint.some (a * z + b) := rfl

private theorem fractional_decomposition (M : Mobius) (hc : M.c ≠ 0)
    (z : ℂ) (hz : M.c * z + M.d ≠ 0) :
    ((M.b * M.c - M.a * M.d) / M.c ^ 2) * (z + M.d / M.c)⁻¹ + M.a / M.c =
      (M.a * z + M.b) / (M.c * z + M.d) := by
  have he : z + M.d / M.c = (M.c * z + M.d) / M.c := by
    field_simp
  rw [he, inv_div]
  field_simp
  ring

/-- The generators needed for the scalar whole-plane field argument. -/
def AffineInversionForm (f : Sphere ≃ₜ Sphere) : Prop :=
  (∃ a b ha, f = affineSphere a b ha) ∨
  ∃ a b c ha, f = ((affineSphere 1 c one_ne_zero).trans
    IGBlueprint.Lib.SphereTopology.invertHomeo).trans (affineSphere a b ha)

theorem mobius_decomposition (M : Mobius) :
    ∃ f : Sphere ≃ₜ Sphere, AffineInversionForm f ∧ ∀ z, f z = M.action z := by
  by_cases hc : M.c = 0
  · have had : M.a * M.d ≠ 0 := by simpa [hc] using M.determinant_ne_zero
    have ha := (mul_ne_zero_iff.mp had).1
    have hd := (mul_ne_zero_iff.mp had).2
    refine ⟨affineSphere (M.a / M.d) (M.b / M.d) (div_ne_zero ha hd),
      Or.inl ⟨_, _, _, rfl⟩, ?_⟩
    intro z
    induction z using OnePoint.rec with
    | infty => simp [Mobius.action, hc]
    | coe w =>
      change OnePoint.some (M.a / M.d * w + M.b / M.d) =
        if M.c * w + M.d = 0 then OnePoint.infty
        else OnePoint.some ((M.a * w + M.b) / (M.c * w + M.d))
      simp only [hc, zero_mul, zero_add, if_neg hd]
      congr 1
      ring
  · have hnum : M.b * M.c - M.a * M.d ≠ 0 := by
      intro h
      apply M.determinant_ne_zero
      linear_combination -h
    have hα : (M.b * M.c - M.a * M.d) / M.c ^ 2 ≠ 0 :=
      div_ne_zero hnum (pow_ne_zero _ hc)
    let t := affineSphere 1 (M.d / M.c) one_ne_zero
    let f := (t.trans IGBlueprint.Lib.SphereTopology.invertHomeo).trans
      (affineSphere _ (M.a / M.c) hα)
    refine ⟨f, Or.inr ⟨_, _, _, _, rfl⟩, ?_⟩
    intro z
    induction z using OnePoint.rec with
    | infty =>
      change affineSphere _ _ hα (OnePoint.some 0) =
        if M.c = 0 then OnePoint.infty else OnePoint.some (M.a / M.c)
      simp [hc]
    | coe w =>
      have ht : t (OnePoint.some w) = OnePoint.some (w + M.d / M.c) := by
        simp [t]
      change affineSphere _ _ hα
        (IGBlueprint.Lib.SphereTopology.invertHomeo (t (OnePoint.some w))) = _
      rw [ht]
      change affineSphere _ _ hα
        (if w + M.d / M.c = 0 then OnePoint.infty else OnePoint.some (w + M.d / M.c)⁻¹) =
        if M.c * w + M.d = 0 then OnePoint.infty
        else OnePoint.some ((M.a * w + M.b) / (M.c * w + M.d))
      have he : w + M.d / M.c = (M.c * w + M.d) / M.c := by
        field_simp
      by_cases hw : M.c * w + M.d = 0
      · simp [he, hw]
      · have hw' : w + M.d / M.c ≠ 0 := by rw [he]; exact div_ne_zero hw hc
        simp only [if_neg hw, if_neg hw', affineSphere_some]
        exact congrArg OnePoint.some (fractional_decomposition M hc w hw)

theorem mobius_homeomorph_exists (M : Mobius) :
    ∃ f : Sphere ≃ₜ Sphere, ∀ z, f z = M.action z := by
  obtain ⟨f, _, hf⟩ := mobius_decomposition M
  exact ⟨f, hf⟩

theorem mobiusHomeomorph_spec (M : Mobius) (z : Sphere) :
    mobiusHomeomorph M z = M.action z :=
  Classical.epsilon_spec (mobius_homeomorph_exists M) z

theorem mobiusHomeomorph_form (M : Mobius) : AffineInversionForm (mobiusHomeomorph M) := by
  obtain ⟨f, hf, hs⟩ := mobius_decomposition M
  have he : mobiusHomeomorph M = f := by
    ext z
    exact (mobiusHomeomorph_spec M z).trans (hs z).symm
  rwa [he]

theorem mobius_action_continuous (M : Mobius) : Continuous M.action := by
  exact (mobiusHomeomorph M).continuous.congr (mobiusHomeomorph_spec M)

theorem mobius_action_bijective (M : Mobius) : Function.Bijective M.action := by
  have h : M.action = mobiusHomeomorph M := (funext (mobiusHomeomorph_spec M)).symm
  rw [h]
  exact (mobiusHomeomorph M).bijective

theorem mobius_collection_measurable (M : Mobius) :
    Measurable (mapCollection (mobiusHomeomorph M)) :=
  (mapCollection_continuous _).measurable

#print axioms mobius_homeomorph_exists
#print axioms mobius_collection_measurable

end CriticalFK.P38
