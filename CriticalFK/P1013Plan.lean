import CriticalFK.P1013Geometry
import CriticalFK.P801Plan

/-! Five independent implication interfaces for P801.Gap10. The two
probabilistic branches share a conditional side-law interface, not a proof
dependency. Counted-to-sample transport and the common real lift are proved
in P1013Base/P1013Geometry. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1013
open S10 P801

/-- Disintegrate an arbitrary preliminary witness on finite WALL windows.
Generalize P202SideLaw.side_one/side_law to Q and jointly test both sides
using SideGaussian and the countable test core; retain their product law.
Use P1013Base.exists_measurable_lift and ae_wallCampbell_iff. Generalize
P209Pole.ae_no_pole via P202Separate.exists_neighbour and the supplied disk
smallness (no old SignedDiskLaw or selected preliminaryLaw assumption). -/
def Gap1 : Prop := S43.U6_1a → S10.U6_1c_disk →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) → JointSideLaws Q L

/-- Canonical geometry on both sides, before matching the given wall list.
Use P801Witness.ae_diskHierarchy_realized, BoundaryComparison's first
clause and disk smallness for the null carpets. Transfer the exterior side
through P201Ext.ex_map/ex_uniq and P201TrLaw, restoring the pole in its cell.
Use JointSideLaws on finite windows and a common measurable conull carrier
for the random-domain geometric event, not uncountable null intersections. -/
def Gap2 : Prop := S43.U6_1a → S10.U6_1c_disk → BoundaryComparison →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) →
      JointSideLaws Q L →
      ∀ᵐ x ∂wallCampbell Q, ∀ s, ∃ D : JordanHierarchy,
        CanonicalSide x L s D ∧ TreeRegular D

/-- Match canonical active cells to geometric descendants, in both
directions. Start from the sideCarpet equality and P201 full coupling
uniqueness; use P203SignedConditional.fibre_signedSamples_product at each
generation and P202Separate.separating_finite to reach every descendant.
Identify physical heights by P205Level.actualLevel_eq and full-field
removal (P204OffWall), never by matching arbitrary enumeration slots. -/
def Gap3 : Prop := S43.U6_1a → S10.U6_1c_disk → S10.U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) →
      JointSideLaws Q L →
      ∀ᵐ x ∂wallCampbell Q, ∀ s (D : JordanHierarchy),
        CanonicalSide x L s D → SideTree (L x) x.1.2 x.2 s D

/-- Strengthen the finite-generation local-set identity to its entire
earlier record. Induct using P201FillMain.ident_stage and P201StageLim.ident_lim,
retaining all previous records in the conditioning kernel; the last-layer
statement P203Generations.generationLayer_reveals alone is insufficient.
Transport the full identities to exterior Dirichlet windows with P201TrLaw
and P201Ext, testing through carpets and the removable chart point. -/
def Gap4 : Prop := S43.U6_1a → FixedFresh

/-- Transport fixed-domain full characters under the two-side product
kernel from JointSideLaws. Retain the opposite restriction and identify
the exterior evaluations by P204OffWall and U6_1c_removal. Use a monotone
class on the marked wall, all earlier layers and exterior generators of
P801.palmPast; exhaust the wall marginal by finite windows. Changes of L
on Campbell-null sets must not change the conclusion. -/
def Gap5 : Prop := S43.U6_1a → S10.U6_1c_disk → S10.U6_1c_removal → FixedFresh →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) →
      JointSideLaws Q L → PalmFresh Q L

/-- Assembly of the exact requested implication, including samplewise
geometry in one lift, both canonical side trees and full finite records. -/
theorem Gap10_of_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) : CriticalFK.P801.Gap10 := by
  intro hF hD hR hB p Q hQ
  obtain ⟨L, hm, he⟩ := exists_measurable_lift hQ
  have hj := h1 hF hD p Q hQ L hm he
  have hg := h2 hF hD hB p Q hQ L hm he hj
  have hi := h3 hF hD hR p Q hQ L hm he hj
  have ht : RegularPalmTrees Q L := by
    filter_upwards [hg, hi] with x hx hy s
    obtain ⟨D, hd, hr⟩ := hx s
    exact ⟨D, hy s D hd, hd.2, hr⟩
  exact fullSphereGibbs_of_regularPalm hQ hm he ht
    (h5 hF hD hR (h4 hF) p Q hQ L hm he hj)

#print axioms ae_wallCampbell_iff
#print axioms exists_measurable_lift
#print axioms fullSphereGibbs_of_regularPalm
#print axioms Gap10_of_plan

end CriticalFK.P1013
