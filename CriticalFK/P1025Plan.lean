import CriticalFK.P1025Factor
import CriticalFK.P1025Support
import CriticalFK.P203Reconstruction

/-! Three independent obligations in the sphere reconstruction step.
The assembly already supplies both deterministic removal and the total
Borel readout. No gap assumes another gap's conclusion. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P1025
open S10

/-- Reindex the canonical side trees by their physical domains and signed
walls. Recover the aligned node heights from the two side traces, starting
with the fixed W.datum. Use P801.SideTree/RealizesHierarchy and the node
comparison in P203SignedGenerations; generation_mean_eq_of_nodes then gives
the scalar tables. Retain one common conull sample set. -/
def Gap1 : Prop := S43.U6_1a → U6_1c_disk → U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    P801.FullSphereGibbs Q → ∃ G : Set WallSample,
      (∀ᵐ x ∂Q, x ∈ G) ∧ GeometricMeans G

/-- Disintegrate finite loop-only Palm windows, and pass the full finite
generation characters to each side. Vanishing residual Green variance and
countable separating tests give deterministic mean-table decoders on a
COMMON conull set. Use P203GenerationVariance/Recovery/Pairings; justify
recharting or local covariance bounds for the exterior side, which is not
covered by the bounded-disk theorem. -/
def Gap2 : Prop := S43.U6_1a → U6_1c_disk → U6_1c_removal →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    P801.FullSphereGibbs Q → ∃ G : Set WallSample,
      (∀ᵐ x ∂Q, x ∈ G) ∧ DecodableMeans G

/-- Transfer finite-carpet bounds to every counted wall using finite
loop-only Palm windows and the full side kernels. P202.Fine.loop and
small_of_neighbour (P202Loops.lean) supply the containing-domain argument;
generalize P202SideLaw's side_law from preliminaryLaw to Q. Do not use its
U6_1b-dependent assembly. Regularity and lift validity are already supplied
by P1025.removable_of_small. -/
def Gap3 : Prop := S43.U6_1a → U6_1c_disk →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    P801.FullSphereGibbs Q → ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W →
      SmallCarpet ⊤ (pt ⁻¹' W.loop.trace)

theorem Gap11_plan (hC : S02.CLE4SphereLaw)
    (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) :
    P801.Gap11 := by
  intro hF hD hR p Q hQ hG
  let : IsProbabilityMeasure Q := hQ.1
  obtain ⟨A, hA, hg⟩ := g1 hF hD hR p Q hQ hG
  obtain ⟨B, hB, hd⟩ := g2 hF hD hR p Q hQ hG
  let C : Set WallSample := {x | x ∈ A ∧ x ∈ B ∧ RemovableSample x ∧
    ∃ W, Occurs x.2 W}
  have hC : ∀ᵐ x ∂Q, x ∈ C := by
    filter_upwards [hA, hB, removable_of_small hQ (g3 hF hD p Q hQ hG),
      ae_nonempty hC hQ]
      with x ha hb hr hn
    exact ⟨ha, hb, hr, hn⟩
  obtain ⟨R, hm, he⟩ := reconstruct_of_injective hC (by
    intro x hx y hy hxy
    exact eq_of_sideMeans hR hg hd hx.1 hy.1 hx.2.1 hy.2.1 hxy
      hx.2.2.1 hy.2.2.1 hx.2.2.2)
  exact (P203.reconstruction_iff_local Q).1 ⟨R, hm, he⟩

end CriticalFK.P1025
