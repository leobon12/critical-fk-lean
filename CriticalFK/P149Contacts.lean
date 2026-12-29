import CriticalFK.S07StatementsContacts

/-! Algebraic portions of the contact argument. These lemmas preserve the
simultaneous quantifier over occurrences: no union of exceptional events is
taken over real labels. -/

noncomputable section
open Set MeasureTheory
namespace CriticalFK.P149
open S07

/-- Constancy on the three generator types suffices for every finite contact
chain, including equal-height minima. -/
theorem contact_images_of_generators {D : Type} (b : Branch D)
    (hdirect : ∀ u w, DirectLink (branchPath b) u w →
      occurrenceImage b u = occurrenceImage b w)
    (htip : ∀ t u w, IsTipCopy (branchPath b) t u →
      IsTipCopy (branchPath b) t w → occurrenceImage b u = occurrenceImage b w)
    (htarget : ∀ u w, IsTargetCopy (branchPath b) u →
      IsTargetCopy (branchPath b) w → occurrenceImage b u = occurrenceImage b w) :
    ∀ u w, Contact (branchPath b) u w → occurrenceImage b u = occurrenceImage b w := by
  intro u w h
  induction h with
  | rel u w h =>
    rcases h with h | ⟨t, hu, hw⟩ | ⟨hu, hw⟩
    · exact hdirect u w h
    · exact htip t u w hu hw
    · exact htarget u w hu hw
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The advertised source homeomorphism implies exact contacts by itself;
the explicit `ExactContacts` field of L5.5d is therefore redundant. -/
theorem exactContacts_of_homeomorphism {D : Type} (b : Branch D)
    (A : AuxiliaryModel (branchPath b)) (hA : PrimeSideModel (branchPath b) A)
    (F : AuxiliaryQuotient (branchPath b) A ≃ₜ AuxiliarySphere)
    (hF : ∀ u, F (auxiliaryProjection (branchPath b) A (A.occurrence u)) =
      OnePoint.some (occurrenceImage b u)) : ExactContacts b := by
  intro u w
  constructor
  · intro he
    apply (hA.2.2.2.1 u w).mp
    apply Quotient.exact
    apply F.injective
    exact (hF u).trans ((congrArg OnePoint.some he).trans (hF w).symm)
  · intro hc
    apply OnePoint.coe_injective
    rw [← hF u, ← hF w]
    exact congrArg F (Quotient.sound ((hA.2.2.2.1 u w).mpr hc))

end CriticalFK.P149
