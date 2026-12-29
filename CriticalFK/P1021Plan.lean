import CriticalFK.P801Plan
import CriticalFK.P1021Marks
import CriticalFK.P1021Roots

/-! The repaired deterministic interface. Root exhaustion is now included in
P801.Gap6; comparison heights still use the single integer shift already given.
The two geometric steps are local descendant transfer and rooted parent
comparison. Neither asserts a probabilistic Gibbs or coupling result. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1021
open S10 P801

/-- Strict descendants of a side avoiding both roots agree as physical
domains, and their means are compared in the retained real lift. -/
def RootAvoidingDescendants (a b : ST3.Sphere) (h k : PlaneField)
    (S T : WallSystem) (d : ℝ) : Prop :=
  ∀ W s, Occurs S W → a ∉ W.side s → b ∉ W.side s →
    ∀ V u, Occurs S V → V.loop.trace ⊆ W.side s → V.side u ⊆ W.side s →
      ∃ X t, Occurs T X ∧ V.side u = X.side t ∧
        realSideMean h V u = realSideMean k X t - d

def RerootingRepaired : Prop :=
  ∀ (p : Bool) (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T → RootExhaustion a S → RootExhaustion b T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy b k T →
    RootedComparison a b h k S T ((j : ℝ) * commonPeriod) →
    RootedComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SeparatorComparison a b h k S T ((j : ℝ) * commonPeriod) →
    SeparatorComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SmallCommonCells univ S T → P208.SameLoops S T

/-- Bounded LOC': compare largest common cells and their parents inside
a side avoiding both roots. Use P209.exists_child, P209.sep_finite, and
P38.SeparatedDomainTree for finite ancestry and strict nesting. Same-parity
actual levels give quantitative STAR via P1019.height_gap_of_multiple
(P1019Lattice); retain the single shift throughout. Handle tangencies by
ProperBoundaryComponent and exclude sphere-union using the common avoided
root. -/
def Gap1 : Prop :=
  ∀ (p : Bool) (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T → RootExhaustion a S → RootExhaustion b T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy b k T →
    RootedComparison a b h k S T ((j : ℝ) * commonPeriod) →
    RootedComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SmallCommonCells univ S T →
    RootAvoidingDescendants a b h k S T ((j : ℝ) * commonPeriod) ∧
    RootAvoidingDescendants b a k h T S (-((j : ℝ) * commonPeriod))

/-- Reroot the matched strict descendants. The least cell of T around the complement of a cell of S
which contains b has this complement as a child (SeparatorComparison), so the separating walls agree. STAR in
both directions matches a cell which avoids both roots and whose parent separates them. PROVED: P1120. -/
def Gap2 : Prop :=
  ∀ (p : Bool) (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T → RootExhaustion a S → RootExhaustion b T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy b k T →
    RootedComparison a b h k S T ((j : ℝ) * commonPeriod) →
    RootedComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SeparatorComparison a b h k S T ((j : ℝ) * commonPeriod) →
    SeparatorComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    RootAvoidingDescendants a b h k S T ((j : ℝ) * commonPeriod) →
    RootAvoidingDescendants b a k h T S (-((j : ℝ) * commonPeriod)) →
    P208.SameLoops S T

theorem Gap6_repaired_plan (h1 : Gap1) (h2 : Gap2) :
    RerootingRepaired := by
  intro p a b h k S T j hS hT ea eb hs ht hc hd hA hA' hm
  obtain ⟨hST, hTS⟩ := h1 p a b h k S T j hS hT ea eb hs ht hc hd hm
  exact h2 p a b h k S T j hS hT ea eb hs ht hc hd hA hA' hST hTS

/-- The two-sided caller already supplies enough data to choose an
exhausting common root; GlobalPairSample needs no stronger premise. -/
theorem sameLoops_of_certificate_repaired (ht : RerootingRepaired) {p : Bool}
    {S T : WallSystem} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hc : GlobalPairSample S T) : P208.SameLoops S T := by
  obtain ⟨h, k, j, hs, hk, hst, hts, hm⟩ := hc
  obtain ⟨a, ea, eb⟩ := exists_common_exhaustion hS hT hm
  exact ht p a a h k S T j hS hT ea eb
    (P801.rooted_of_spherical hs a) (P801.rooted_of_spherical hk a)
    (P801.rootedComparison_of_full hst a a)
    (P801.rootedComparison_of_full hts a a)
    (P801.separator_one_root a h k S T _) (P801.separator_one_root a k h T S _) hm

/-- The exhaustion repair is now installed in the shared P801 interface. -/
theorem Gap6_plan (h1 : Gap1) (h2 : Gap2) : P801.Gap6 :=
  Gap6_repaired_plan h1 h2

end CriticalFK.P1021
