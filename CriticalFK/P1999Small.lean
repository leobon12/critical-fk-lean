import CriticalFK.P1999Defs
import CriticalFK.P656Root

/-! P1999: two caps of one disk have the same size; a turned cap has the same birth key. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 I01

theorem side_card {n : ℕ+} (M : Decorated n) : Nat.card (TutteSide M) = 6 * (n : ℕ) := by
  have h : Nat.card (TutteSide M) = Nat.card (ST1.Flag n ⊕ Dart n) := Nat.card_congr (Equiv.sumCongr (Equiv.refl _) (P70.triangleEquivDart M))
  rw [h, Nat.card_eq_fintype_card]
  simp [ST1.Flag, Dart]; ring

theorem same_index {p : ℕ} {E : Disk p} (J K : JoinedDisk p E) : J.index = K.index := by
  have h := Nat.card_congr (J.darts.trans K.darts.symm)
  rw [side_card, side_card] at h
  have h1 : ∀ k, (ST4.size k : ℕ) = k + 1 := fun _ => rfl
  rw [h1, h1] at h
  omega

section turn
variable {p : ℕ} (hp : 0 < p) {D E : Disk p} {i : ℕ} {r : DiskDart E ≃ DiskDart D} (hr : S48.IsReroot ⟨p,E⟩ ⟨p,D⟩ i r) (J : JoinedDisk p D)

/-- The cap read from the slot i. -/
def turned : JoinedDisk p E := P911.turnCap hr hp J

theorem turned_dart (a : DiskDart E) : (turned hp hr J).interior.dart a = J.interior.dart (r a) := rfl

theorem turned_boundary : (turned hp hr J).interior.boundary = J.interior.boundary.rotate i :=
  P656.atRoot_boundary J.interior hr

theorem turned_key : (turned hp hr J).interior.key = J.interior.key := by
  have h : ∀ l l' : List ℕ, l.Perm l' → l.mergeSort (· ≤ ·) = l'.mergeSort (· ≤ ·) := fun l l' h => by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_ ?_
    · simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (by simp; omega) (by simp; omega) l
    · simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (by simp; omega) (by simp; omega) l'
    · exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)
  unfold EmbeddedDisk.key
  rw [turned_boundary, h _ _ (List.rotate_perm _ _)]
  have h1 : ∀ J' : JoinedDisk p E, J'.interior.filling.1 = p := fun _ => rfl
  have h2 : J.interior.filling.1 = p := rfl
  simp only [h1, h2, hp.ne', ite_false]; rfl
end turn
end CriticalFK.P1999
