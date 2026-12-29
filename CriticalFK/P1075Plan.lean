import CriticalFK.P1075Disintegration
import CriticalFK.P1075Pole
import CriticalFK.P1075Outline

/-! The remaining implications can be proved independently. In particular,
the pole branches take the conditional side-law interface as a premise;
they do not depend on an instance of the analytic branch. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1075
open S10 P1013

/-- Extend `P1075.pair_one` simultaneously along the countable test cores
of two finite unions of rational balls. Use `P202.exists_fb`,
`Lib.N27_1Fin.exists_seq_test`, dominated convergence, and
`MoT.S11C3.pair_law_ext` (MoT/S11C3B.lean). The kernel and its joint law
are already constructed in P1075Disintegration; retain the product law,
not only its marginals. -/
def Gap1 : Prop :=
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) → SideKernels Q L

/-- Transfer boundedness of a two-valued side layer through the finite
conditional kernels. Adapt P209Pole.side_transfer/ae_side_bounded to Q,
using P202.ae_bounded_trace and the family clause of S43.U6_1a.
P202.measurable_firstLayer makes the bounded-trace event measurable;
exhaust the sigma-finite wall marginal, as in P202.ae_cam_of.
No disk smallness or second-wall assertion is needed. -/
def Gap2 : Prop := S43.U6_1a →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) → SideKernels Q L →
      ∀ s, ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace →
        Bornology.IsBounded (sideLayer x s).trace

/-- Exclude a system whose sole loop runs through the pole. Only this
case needs a second loop; P1075.no_pole_of_neighbour handles the rest.
Use the whole-plane marginal in PreliminaryCoupling and its disk nesting,
or a direct field-marginal exclusion of the singleton event; transport
with P1013.ae_wallCampbell_iff. P202Atoms.ae_second is NOT a substitute:
it assumes reconstruction, absent here. Disk smallness alone cannot be
applied to a side of a loop through the pole. -/
def Gap3 : Prop := S43.U6_1a → U6_1c_disk →
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
    ∀ L : PalmSample → PlaneField, Measurable L →
      (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) → SideKernels Q L →
      PoleHasNeighbour Q

/-- Assembly of the exact requested target. The geometric pole step and
finite-window assembly are proved, not additional gaps. -/
theorem Gap1_of_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) :
    CriticalFK.P1013.Gap1 := by
  apply Gap1_outline h1
  intro hF hD p Q hQ L hm he hs
  exact no_pole_of_neighbour hQ (h3 hF hD p Q hQ L hm he hs)
    (h2 hF p Q hQ L hm he hs)

#print axioms Gap1_of_plan
end CriticalFK.P1075
