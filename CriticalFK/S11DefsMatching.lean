import CriticalFK.S11DefsProtection
import CriticalFK.S10DefsSweep

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.S11

def firstTrueContact (U : Window) (c : DirectedPortion) (s t : ℝ) : ℝ :=
  sInf (insert t {u | u ∈ Ioc s t ∧ c.run u ∈ frontier (onSphere U)})

def firstDirection (U : Window) (f : SphereMap)
    (c : DirectedPortion) (s t : ℝ) : FirstBoundaryDirection :=
  if ∃ u ∈ Ioc s t, c.run u ∈ frontier (onSphere U) then
    some (decide (0 < (value (InverseOn f (closure half)
      (c.run (firstTrueContact U c s t)))).re))
  else none

def CommonIncoming (p q : DirectedPortion) : Prop :=
  ∃ a : DirectedPortion, a.Nontrivial ∧ a.Prefix p ∧ a.Prefix q

def CommonTerminal (p q : DirectedPortion) : Prop :=
  ∃ a : DirectedPortion, a.Nontrivial ∧ a.rev.Prefix p.rev ∧ a.rev.Prefix q.rev

/-- The boundary grouping of p. 102: a contact common to both portions lies on the same
flank of the two paths (the sign of the chart coordinate, as in `firstDirection`). -/
def SameGrouping (U : Window) (f g : SphereMap) (p q : DirectedPortion)
    (s t u v : ℝ) : Prop :=
  ∀ m ∈ frontier (onSphere U), m ∈ (p.part s t).trace → m ∈ (q.part u v).trace →
    m ≠ p.start → m ≠ q.start →
      (0 < (value (InverseOn f (closure half) m)).re ↔
        0 < (value (InverseOn g (closure half) m)).re)

/-- Last clause: from a common source no direction is needed; for a common target it is
"already determined by the boundary grouping and linear order away from the source"
(p. 102), so the grouping has to be the same; otherwise the first directions agree. -/
def MatchingPortions (U D V : Window) (f g : SphereMap)
    (p q : DirectedPortion) (s t u v : ℝ) : Prop :=
  0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
  onSphere U ∩ onSphere V = onSphere D ∩ onSphere V ∧
  HasRoom V (p.part s t) ∧ HasRoom V (q.part u v) ∧
  (CommonIncoming (p.part s t) (q.part u v) ∨
    (s = 0 ∧ u = 0 ∧ p.start = q.start)) ∧
  (CommonTerminal (p.part s t) (q.part u v) ∨
    (t = 1 ∧ v = 1 ∧ p.finish = q.finish)) ∧
  ((s = 0 ∧ u = 0) ∨
    (t = 1 ∧ v = 1 ∧ p.finish = q.finish ∧ SameGrouping U f g p q s t u v) ∨
    firstDirection U f p s t = firstDirection D g q u v)

/-- A completely geometric fan contract used by the marker lemma. Its
crosscut, ordinary-endpoint and common-prefix properties are S10/L6.5 inputs,
not the finite-marker conclusion. The common source is a boundary point, as in
`S10.OrdinaryTargets`: infinitely many disjoint spokes from an interior source are no
crosscuts, and no finite marker list meets them. -/
def GeometricFan (U : Window) (x : Sph) (p : ℕ → DirectedPortion) : Prop :=
  x ∈ frontier (onSphere U) ∧
  S10.IsJordanWindow U ∧ S10.FanCrosscuts U p ∧
  S10.DenseBoundaryCrosscuts U p ∧
  (∀ i, (p i).Simple ∧ (p i).start = x ∧
    (p i).finish ∈ frontier (onSphere U) ∧ (p i).trace ⊆ closure (onSphere U)) ∧
  (∀ i j, S10.MeetsOnlyOnCommonPrefix (p i) (p j)) ∧
  (∀ i a, a ∈ S10.fanExcursions U p →
    ((p i).trace ∩ a.openTrace).Nonempty →
    ∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ (p i).part s t = a) ∧
  ∀ i s t, 0 ≤ s → s < t → t ≤ 1 →
    ∃ u ∈ Ioo s t, (p i).run u ∈ onSphere U

def MarkerConclusion {m : ℕ} (U : Fin m → Window)
    (p : Fin m → ℕ → DirectedPortion) (inner outer : Set Sph) : Prop :=
  ∃ markers : List DirectedPortion,
    (∀ a ∈ markers, ∃ i, IsInteriorMarker (onSphere (U i)) a) ∧
    ∀ i n s t, IsPassage inner outer (p i n) s t →
      ∃ a ∈ markers, Traverses (p i n) a s t

example (U : Window) (f : SphereMap) (p : DirectedPortion) (s t : ℝ)
    (h : ¬ ∃ u ∈ Ioc s t, p.run u ∈ frontier (onSphere U)) :
    firstDirection U f p s t = none := by rw [firstDirection, if_neg h]
example (inner outer : Set Sph) :
    MarkerConclusion (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) inner outer :=
  ⟨[], by simp, fun i => i.elim0⟩

end CriticalFK.S11
