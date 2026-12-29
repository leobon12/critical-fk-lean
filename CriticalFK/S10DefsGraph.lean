import CriticalFK.S10DefsComparison
import IGBlueprint.S31WindingData

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

structure WallGraph where
  ordinary : WallSystem
  shifted : WallSystem
  base : Wall
  side : Side

def WallGraph.gasket (G : WallGraph) : Region := sideCarpet G.ordinary G.base G.side

def WallGraph.vertex (G : WallGraph) (L : ST3.Loop) : Prop :=
  L = G.base.loop ∨ (∃ W, DirectChild G.ordinary G.base G.side W ∧ L = W.loop) ∨
    ∃ W, Occurs G.shifted W ∧ L = W.loop ∧ L.trace ⊆ G.gasket ∧
      (L.trace ∩ G.base.side G.side).Nonempty

def WallGraph.kind (G : WallGraph) (L : ST3.Loop) : Bool :=
  decide (L ≠ G.base.loop ∧ ¬ ∃ W, DirectChild G.ordinary G.base G.side W ∧ L = W.loop)

def WallGraph.adjacent (G : WallGraph) (L M : ST3.Loop) : Prop :=
  G.vertex L ∧ G.vertex M ∧ L ≠ M ∧ (L.trace ∩ M.trace).Nonempty

inductive WallWalk (G : WallGraph) : ST3.Loop → ST3.Loop → ℕ → Prop
  | nil (L) (hL : G.vertex L) : WallWalk G L L 0
  | cons {L M N n} (h : G.adjacent L M) (rest : WallWalk G M N n) :
      WallWalk G L N (n + 1)

/-- Infinity for unreachable vertices; an empty infimum is not zero here. -/
def graphDistance (G : WallGraph) (L : ST3.Loop) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧ WallWalk G G.base.loop L n}

def graphBall (G : WallGraph) (j : ℕ) : Region :=
  ⋃ L : ST3.Loop, ⋃ (_ : G.vertex L ∧ graphDistance G L ≤ j), L.trace

/-- Zero arcs are allowed for constant paths. Every nonconstant piece is an
actual wall subarc; hidden outside connectivity is not an admissible piece. -/
inductive FiniteWallArcs (G : WallGraph) (j : ℕ) : Curve → Prop
  | point (z : Sph) (hz : z ∈ graphBall G j) : FiniteWallArcs G j (Curve.const z)
  | arc (a : Curve) (L : ST3.Loop) (hL : G.vertex L)
      (hd : graphDistance G L ≤ j) (hs : a.Simple) (ha : a.trace ⊆ L.trace) :
      FiniteWallArcs G j a
  | join {a b : Curve} (ha : FiniteWallArcs G j a) (hb : FiniteWallArcs G j b)
      (he : a.finish = b.start) : FiniteWallArcs G j (a.join b)

def ShortConnections (G : WallGraph) (j : ℕ) : Prop :=
  ∀ x ∈ graphBall G j, ∀ ε > 0, ∃ δ > 0,
    ∀ y ∈ graphBall G j, sdist x y < δ → ∃ a : Curve,
      FiniteWallArcs G j a ∧ a.start = x ∧ a.finish = y ∧ sDiam a.trace < ε

def OrderedApproximation (G : WallGraph) : Prop :=
  ∀ a : Curve, a.trace ⊆ G.gasket →
    (∃ j, a.start ∈ graphBall G j ∧ a.finish ∈ graphBall G j) →
    ∀ ε > 0, ∀ N : Region, IsOpen N → a.trace ⊆ N →
    ∀ Z : Set ℂ, IsCompact Z → Disjoint (pt '' Z) a.trace →
    ∃ j : ℕ, ∃ b : Curve,
      FiniteWallArcs G j b ∧ b.start = a.start ∧ b.finish = a.finish ∧
      Curve.fd a b < ε ∧ b.trace ⊆ N ∧ Disjoint (pt '' Z) b.trace ∧
      (a.start = a.finish → ∀ z ∈ Z, ∀ k : ℤ, a.winds z k ↔ b.winds z k)

def graphAt (J : AuxiliaryField) (W : Wall) (s : Side) : WallGraph :=
  ⟨walls false J, walls true J, W, s⟩

example (G : WallGraph) : WallWalk G G.base.loop G.base.loop 0 :=
  WallWalk.nil _ (Or.inl rfl)
example (G : WallGraph) (L : ST3.Loop) : ¬ G.adjacent L L := by
  simp [WallGraph.adjacent]

end CriticalFK.S10
