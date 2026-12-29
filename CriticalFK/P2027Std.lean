import CriticalFK.P2027Read

/-! P2027: the space of explorations without ends is standard Borel. -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990 P1998 P2085
open P1897 (bk af)

instance keep_standard : StandardBorelSpace Keep := by
  have h1 : StandardBorelSpace S09.SphereMarked := inferInstance
  have h2 : StandardBorelSpace Sphered := @StandardBorelSpace.prod _ _ _ _ h1 inferInstance
  have h3 : StandardBorelSpace S10.WallSample := P1622.walls_standard
  have h4 : StandardBorelSpace (Sphered × S10.WallSample) := @StandardBorelSpace.prod _ _ _ _ h2 h3
  exact @StandardBorelSpace.prod _ _ _ _ h4 P1990.base_standard

instance keep_nonempty : Nonempty Keep := by
  have h : Nonempty Explored := inferInstance
  exact h.elim fun r => ⟨keep r⟩

end CriticalFK.P2027
