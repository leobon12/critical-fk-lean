import CriticalFK.S08DefsPeeling

noncomputable section
open Set
open scoped Classical
namespace CriticalFK.S08

def diskVertex {p : ℕ} (D : S03.Disk p) (a : S03.DiskDart D) : FillingVertex ⟨p, D⟩ :=
  match D with
  | .inl _ => a.elim0
  | .inr T => (ST1.vertexGraph (ST1.representative T.2.val).1.val).connectedComponentMk a

def sphereVertex (T : S03.ColoredSphere) (a : ST1.Dart T.1) :
    ST1.Vertex (ST1.representative T.2.val).1.val :=
  (ST1.vertexGraph (ST1.representative T.2.val).1.val).connectedComponentMk a

/-- The vertex injections commute with the ACTUAL dart identification, not
merely with arbitrary cardinality embeddings. Any exterior incidence is at
an intrinsic boundary vertex, including the unique vertex of T_0. -/
def RingIncidence {k l : ℕ} (w : S03.RingWord k l) (D : S03.Disk k) (E : S03.Disk l)
    (T : S03.ColoredSphere) : Prop :=
  ∃ e : ST1.Dart T.1 ≃ S03.RingDart D E,
    (∀ a, e (ST1.edgeFlip T.1 a) = S03.ringFlip D E (e a)) ∧
    (∀ a, e (ST1.faceRotation (ST1.representative T.2.val).1.val a) =
      S03.ringNext w D E (e a)) ∧
    ∃ i : FillingVertex ⟨k, D⟩ ↪ ST1.Vertex (ST1.representative T.2.val).1.val,
    ∃ j : FillingVertex ⟨l, E⟩ ↪ ST1.Vertex (ST1.representative T.2.val).1.val,
      (∀ a, i (diskVertex D a) = sphereVertex T (e.symm (.inl (.inl a)))) ∧
      (∀ a, j (diskVertex E a) = sphereVertex T (e.symm (.inl (.inr a)))) ∧
      Disjoint (Set.range i) (Set.range j) ∧
      (∀ v a, i v = sphereVertex T a →
        (¬ ∃ d : S03.DiskDart D, e a = .inl (.inl d)) → IntrinsicBoundary ⟨k, D⟩ v) ∧
      (∀ v a, j v = sphereVertex T a →
        (¬ ∃ d : S03.DiskDart E, e a = .inl (.inr d)) → IntrinsicBoundary ⟨l, E⟩ v)

/-- `nearestBase` is the unwrapped position. This wrapper is the actual
cyclic base index, including zero runs and the endpoint of a whole turn. -/
def nearestCyclicBase (counts : List ℕ) (height : ℕ) : ℕ :=
  nearestBase counts height % counts.length

example : nearestCyclicBase [0, 0] 0 = 0 := by decide
example : nearestCyclicBase [] 0 = 0 := by decide

example (D : S03.Disk 0) (a : S03.DiskDart D) :
    diskVertex D a = diskVertex D a := rfl

end CriticalFK.S08
