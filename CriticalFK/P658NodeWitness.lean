import CriticalFK.P658Data

/-! A constructor for the new finite-data interface from CallerExplores.
There is no extra incidence or independence axiom in NodeData. The lifetime
and entry-position limits belong to Numbers, not this finite constructor;
the strengthened CallerNear therefore requires no new NodeData field. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P658
open S48

theorem nodeData_of_callerExplores (hCaller : CriticalFK.S48.CallerExplores)
    (D : S08.Filling) (J : I01.JoinedDisk D.1 D.2)
    (hchosen : I01.joinedDisk D.2 = some J) (hJ : J.Exact) :
    ∀ᵐ u ∂I01.seedsLaw, ∀ w a c, fanFrom J u w a = some c →
      (c.target (seeded J u)).isSome →
      Nonempty (NodeData (fun _ => (D, u)) (fun _ => w) a) := by
  filter_upwards [hCaller D J hJ] with u hu
  intro w a c hc ht
  obtain ⟨τ, E, r, l, hr, _, hl⟩ := hu w a c hc ht
  let L : LevelData :=
    ⟨fun _ => (E, τ), fun _ => callerSplit (seeded J u) c,
      fun _ => callerSteps (seeded J u) c, fun _ => l, fun _ _ => 0⟩
  exact ⟨{
    offset := 0
    level := L
    cap := fun _ => J
    chosen := fun _ => hchosen
    exact := fun _ => hJ
    caller := fun _ => c
    reads := fun _ => hc
    reroot := fun _ => r
    isReroot := fun _ => hr
    split := fun _ => rfl
    word := fun _ => rfl
    trace := fun _ i ev hev => hl i ev hev }⟩

#print axioms nodeData_of_callerExplores
end CriticalFK.P658
