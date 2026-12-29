import CriticalFK.S03DefsDisks
import CriticalFK.S09DefsConditioning

/-! Boundary labels are occurrences in the root face, not distinct vertices.
The underlying disks, rotations and vertices are S03/ST1 objects. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.S09

def boundaryEqual {p : ℕ} (D : S03.Disk p) (i j : ℕ) : Prop :=
  match D with
  | .inl _ => True
  | .inr T =>
    let M := (ST1.representative T.2.val).1
    (ST1.vertexGraph M.val).connectedComponentMk
        (((ST1.faceRotation M.val) ^ i) (ST1.root T.1)) =
      (ST1.vertexGraph M.val).connectedComponentMk
        (((ST1.faceRotation M.val) ^ j) (ST1.root T.1))

/-- Shorter cyclic distance; the empty boundary contributes zero. -/
def cyclicSeparation (p i j : ℕ) : ℕ :=
  let d := (j + p - i % p) % p
  min d (p - d)

def maximalPinch {p : ℕ} (D : S03.Disk p) : ℕ :=
  ((Finset.range p).product (Finset.range p)).sup fun ij =>
    if boundaryEqual D ij.1 ij.2 then cyclicSeparation p ij.1 ij.2 else 0

def pinchEvent (p : ℕ) (ε : ℝ) : Set (S03.Disk p) :=
  {D | ε * p ≤ (maximalPinch D : ℝ)}

@[simp] theorem maximalPinch_zero (D : S03.Disk 0) : maximalPinch D = 0 := by
  simp [maximalPinch]

@[simp] theorem cyclicSeparation_self (p i : ℕ) (hp : 0 < p) (hi : i < p) :
    cyclicSeparation p i i = 0 := by
  simp [cyclicSeparation, Nat.mod_eq_of_lt hi, Nat.add_sub_cancel_left]

theorem boundaryEqual_refl {p : ℕ} (D : S03.Disk p) (i : ℕ) : boundaryEqual D i i := by
  cases D <;> simp [boundaryEqual]

end CriticalFK.S09
