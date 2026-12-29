import CriticalFK.P73PointInsertion
import CriticalFK.S03DefsGluing

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

instance diskDartFintype {p : ℕ} (D : Disk p) : Fintype (DiskDart D) := by
  cases D <;> dsimp [DiskDart] <;> infer_instance

def diskFlipPerm {p : ℕ} (D : Disk p) : Perm (DiskDart D) :=
  match D with
  | .inl _ => 1
  | .inr D => edgeFlip D.1

def diskRotationPerm {p : ℕ} (D : Disk p) : Perm (DiskDart D) :=
  match D with
  | .inl _ => 1
  | .inr D => (representative D.2.val).1.val

def diskFacePerm {p : ℕ} (D : Disk p) : Perm (DiskDart D) :=
  (diskRotationPerm D)⁻¹ * diskFlipPerm D

abbrev CapDart {p : ℕ} (D : Disk p) := DiskDart D ⊕ Unit

/-- A new uncrossed half-edge at the prescribed boundary corner. -/
def capRotation {p : ℕ} (D : Disk p) : Perm (CapDart D) :=
  match D with
  | .inl _ => 1
  | .inr D => pointInsert (representative D.2.val).1.val (root D.1)

def capFlip {p : ℕ} (D : Disk p) : Perm (CapDart D) :=
  sumCongr (diskFlipPerm D) (Equiv.refl Unit)

def capFace {p : ℕ} (D : Disk p) : Perm (CapDart D) :=
  (capRotation D)⁻¹ * capFlip D

theorem capFace_positive {p : ℕ} (D : PositiveDisk p) :
    capFace (.inr D) = pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1) := by
  exact pointInsert_inv_mul (representative D.2.val).1.val (edgeFlip D.1) (root D.1)

theorem capFlip_new {p : ℕ} (D : Disk p) : capFlip D (.inr ()) = .inr () := rfl

theorem capFlip_involutive {p : ℕ} (D : Disk p) : Function.Involutive (capFlip D) := by
  rintro (a | ⟨⟩)
  · cases D with
    | inl u => exact Fin.elim0 a
    | inr D => exact congrArg Sum.inl (P72.flip_flip a)
  · rfl

theorem capFlip_fixed_iff {p : ℕ} (D : Disk p) (a : CapDart D) :
    capFlip D a = a ↔ a = .inr () := by
  rcases a with a | ⟨⟩
  · cases D with
    | inl u => exact Fin.elim0 a
    | inr D =>
      change Dart D.1 at a
      change Sum.inl (edgeFlip D.1 a) = (Sum.inl a : Dart D.1 ⊕ Unit) ↔
        (Sum.inl a : Dart D.1 ⊕ Unit) = .inr ()
      simp only [Sum.inl.injEq, P72.flip_ne, Sum.inl_ne_inr]
  · constructor
    · intro _
      congr
    · intro h
      rw [h, capFlip_new]

theorem capDart_card {p : ℕ} (D : Disk p) :
    Fintype.card (CapDart D) = 2 * diskEdges D + 1 := by
  rw [Fintype.card_sum, Fintype.card_unit]
  congr 1
  cases D with
  | inl u =>
    change Fintype.card (Fin 0) = 2 * 0
    simp
  | inr D =>
    change Fintype.card (Dart D.1) = 2 * (D.1 : ℕ)
    simp [Dart, Nat.mul_comm]

theorem cap_euler {p : ℕ} (D : Disk p) :
    cycleCount (capRotation D) + cycleCount (capFace D) = diskEdges D + 2 := by
  cases D with
  | inl u =>
    have hf : capFace (.inl u) = (1 : Perm (CapDart (.inl u))) := by
      apply Equiv.ext
      rintro (a | ⟨⟩)
      · exact Fin.elim0 a
      · rfl
    rw [hf]
    change cycleCount (1 : Perm (CapDart (.inl u))) + cycleCount 1 = 0 + 2
    rw [cycleCount_one]
    simp [CapDart, DiskDart, Nat.card_eq_fintype_card]
  | inr D =>
    rw [capFace_positive]
    change cycleCount (pointInsert (representative D.2.val).1.val (root D.1)) +
      cycleCount (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1)) =
        (D.1 : ℕ) + 2
    rw [cycleCount_pointInsert, cycleCount_pointPrepend, cycleCount_rotation, cycleCount_rotation]
    exact (representative D.2.val).1.property.2

theorem cap_face_count {p : ℕ} (D : Disk p) :
    cycleCount (capFace D) = diskVolume D + 1 := by
  cases D with
  | inl u =>
    have hf : capFace (.inl u) = (1 : Perm (CapDart (.inl u))) := by
      apply Equiv.ext
      rintro (a | ⟨⟩)
      · exact Fin.elim0 a
      · rfl
    rw [hf, cycleCount_one]
    simp [CapDart, DiskDart, Nat.card_eq_fintype_card, diskVolume]
  | inr D =>
    rw [capFace_positive]
    change cycleCount (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1)) =
      Fintype.card (Face (representative D.2.val).1.val) - 1 + 1
    rw [cycleCount_pointPrepend, cycleCount_rotation]
    have h := face_count_positive (representative D.2.val).1
    change Fintype.card (Face _) = Fintype.card (Face _) - 1 + 1
    omega

#print axioms cap_euler
#print axioms cap_face_count
end CriticalFK.P73
