import CriticalFK.S03DefsDisks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P73
open ST1 S03

theorem sum_faceDegree {e : ℕ+} (M : PlanarMap e) :
    ∑ f : Face M.val, faceDegree M f = 2 * (e : ℕ) := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Dart e)) (Finset.univ : Finset (Face M.val)) (faceOf M)
  simpa [faceDegree, faceDarts, Dart, Nat.mul_comm] using h

theorem sum_crossedDegree {e : ℕ+} (T : Decorated e) :
    ∑ f : Face T.1.val, crossedDegree T f = 2 * T.2.card := by
  have hf : ∀ f : Face T.1.val,
      (faceDarts T.1 f).filter (fun a => a.1 ∈ T.2) =
      (Finset.univ.filter (fun a : Dart e => a.1 ∈ T.2)).filter
        (fun a => faceOf T.1 a = f) := by
    intro f
    ext a
    simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  simp only [crossedDegree, hf]
  have he : Finset.univ.filter (fun a : Dart e => a.1 ∈ T.2) =
      T.2 ×ˢ (Finset.univ : Finset Bool) := by ext a; simp
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun a : Dart e => a.1 ∈ T.2))
    (Finset.univ : Finset (Face T.1.val)) (faceOf T.1)
  simpa [he, Nat.mul_comm] using h

theorem face_count_positive {e : ℕ+} (M : PlanarMap e) :
    0 < Fintype.card (Face M.val) := by
  let : Nonempty (Face M.val) := ⟨faceOf M (root e)⟩
  exact Fintype.card_pos

theorem disk_incidence {e : ℕ+} {p : ℕ} {T : Decorated e} (h : IsDisk p T) :
    3 * (Fintype.card (Face T.1.val) - 1) + p = 2 * (e : ℕ) := by
  let r := faceOf T.1 (root e)
  have he : (∑ f ∈ (Finset.univ : Finset (Face T.1.val)).erase r,
      faceDegree T.1 f) = 3 * (Fintype.card (Face T.1.val) - 1) := by
    calc
      _ = ∑ _f ∈ (Finset.univ : Finset (Face T.1.val)).erase r, 3 := by
        apply Finset.sum_congr rfl
        intro f hf
        exact (h.2.2.2.1 f (Finset.mem_erase.mp hf).1).1
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ r), Nat.mul_comm]
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Face T.1.val))
    (faceDegree T.1) (Finset.mem_univ r)
  rw [he, h.2.1, sum_faceDegree] at hs
  exact hs

theorem disk_crossed_count {e : ℕ+} {p : ℕ} {T : Decorated e} (h : IsDisk p T) :
    T.2.card = Fintype.card (Face T.1.val) - 1 := by
  let r := faceOf T.1 (root e)
  have he : (∑ f ∈ (Finset.univ : Finset (Face T.1.val)).erase r,
      crossedDegree T f) = 2 * (Fintype.card (Face T.1.val) - 1) := by
    calc
      _ = ∑ _f ∈ (Finset.univ : Finset (Face T.1.val)).erase r, 2 := by
        apply Finset.sum_congr rfl
        intro f hf
        exact (h.2.2.2.1 f (Finset.mem_erase.mp hf).1).2
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ r), Nat.mul_comm]
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Face T.1.val))
    (crossedDegree T) (Finset.mem_univ r)
  rw [he, h.2.2.1, sum_crossedDegree] at hs
  omega

def diskEdges {p : ℕ} : Disk p → ℕ
  | .inl _ => 0
  | .inr T => T.1

theorem disk_volume_perimeter {p : ℕ} (D : Disk p) :
    3 * diskVolume D + p = 2 * diskEdges D := by
  cases D with
  | inl u => simp [diskVolume, diskEdges, u.property]
  | inr T => exact disk_incidence T.2.property

theorem disk_volume_parity {p : ℕ} (D : Disk p) :
    diskVolume D % 2 = p % 2 := by
  have h := disk_volume_perimeter D
  omega

#print axioms disk_volume_perimeter
#print axioms disk_volume_parity
end CriticalFK.P73
