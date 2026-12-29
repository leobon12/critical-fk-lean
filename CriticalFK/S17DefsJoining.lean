import CriticalFK.S17DefsExtraction

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- Concatenate chronological instructions, intersecting the two join ports. -/
def appendPorts {X : Type*} (p q : PortInstruction X) : PortInstruction X where
  segments := p.segments + q.segments
  port := fun i =>
    if h : i.val < p.segments then p.port ⟨i.val, by omega⟩ else
    if h' : i.val = p.segments then p.port (Fin.last _) ∩ q.port 0 else
      q.port ⟨i.val - p.segments, by omega⟩
  tube := fun i =>
    if h : i.val < p.segments then p.tube ⟨i.val, h⟩ else
      q.tube ⟨i.val - p.segments, by omega⟩

/-- Surgery is confined to an open neighborhood that avoids all other ports
and lies in both terminal tubes. All margins precede the graph limit. -/
def JoinMargin {O : Window} (p q : PortInstruction O) (y : O) (V : Set O) : Prop :=
  IsOpen V ∧ y ∈ V ∧ V ⊆ p.port (Fin.last _) ∩ q.port 0 ∧
    (∀ i : Fin (p.segments + 1), i.val < p.segments → Disjoint V (p.port i)) ∧
    (∀ i : Fin (q.segments + 1), 0 < i.val → Disjoint V (q.port i)) ∧
    ∃ (a : Fin p.segments) (b : Fin q.segments), a.val + 1 = p.segments ∧
      b.val = 0 ∧ V ⊆ p.tube a ∩ q.tube b

theorem appendPorts_segments {X : Type*} (p q : PortInstruction X) :
    (appendPorts p q).segments = p.segments + q.segments := rfl

end CriticalFK.S17
