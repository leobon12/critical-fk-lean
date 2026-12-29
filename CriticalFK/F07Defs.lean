import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Powerset

/-!
Integer algebra underlying Lemmas 7.11 and 7.12, pp. 116–119.
The geometric slot-counting assertions are expressed as explicit hypotheses;
no definition of a mosaic or assertion about Cauchy trajectories is made here.
-/
namespace CriticalFK.F07

abbrev IntVec (n : ℕ) := Fin n → ℤ

/-- Project all rows belonging to patch `b`, including retained size/end rows. -/
def patchMap {B : Type*} {n : ℕ} {d : B → ℕ}
    (M : IntVec n →ₗ[ℤ] ((b : B) → IntVec (d b))) (b : B) :=
  (LinearMap.proj b).comp M

/-- A zero image is allowed, including when the patch index set is empty. -/
def SinglePatch {B : Type*} {d : B → ℕ} (v : (b : B) → IntVec (d b)) : Prop :=
  ∀ b b', b ≠ b' → v b = 0 ∨ v b' = 0

def SplitImage {B : Type*} {n : ℕ} {d : B → ℕ}
    (M : IntVec n →ₗ[ℤ] ((b : B) → IntVec (d b))) : Prop :=
  LinearMap.range M = Submodule.pi Set.univ (fun b => LinearMap.range (patchMap M b))

/-- An exact integer coset, not its real span or its saturation. -/
def affineLattice {V : Type*} [AddCommGroup V] [Module ℤ V]
    (L : Submodule ℤ V) (c : V) : Set V := {x | x - c ∈ L}

/-- The finite coordinate box supplied by a local-complexity bound. -/
def intBox (n R : ℕ) : Set (IntVec n) :=
  {x | ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ)}

/-- A lattice together with ordered discrepancy cosets and a constant coset.
Using cosets makes comparison possible even as the lattice varies. -/
abbrev LocalType (n k : ℕ) :=
  Submodule ℤ (IntVec n) × (Fin k → Set (IntVec n)) × Set (IntVec n)

def localType {n k : ℕ} (L : Submodule ℤ (IntVec n))
    (C : Fin k → IntVec n) (c : IntVec n) : LocalType n k :=
  (L, (fun a => affineLattice L (C a)), affineLattice L c)

/-- The three bounded-count conclusions used on p. 119. There is no bound
on the number of generators, the source dimension, or the transport history. -/
def BoundedLocalType {n k : ℕ} (R : ℕ) (T : LocalType n k) : Prop :=
  ∃ S : Set (IntVec n), S ⊆ intBox n R ∧
    ∃ C : Fin k → IntVec n, (∀ a, C a ∈ intBox n R) ∧
      ∃ c ∈ intBox n R, T = localType (Submodule.span ℤ S) C c

end CriticalFK.F07
