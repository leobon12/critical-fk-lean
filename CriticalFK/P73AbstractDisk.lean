import CriticalFK.P73DiskClass
import CriticalFK.P72Encode

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {α : Type} [Finite α]

def cycleSize (ν : Perm α) (a : α) : ℕ := Nat.card {b : α // ν.SameCycle a b}

def crossedCycleSize (ν : Perm α) (P : α → Prop) (a : α) : ℕ :=
  Nat.card {b : α // ν.SameCycle a b ∧ P b}

/-- Disk conditions on an arbitrary finite dart type. Planarity is supplied by
the labelled realization; these conditions specify its faces and coloring. -/
def AbstractDisk (p : ℕ) (φ ν : Perm α) (P : α → Prop) (r : α) : Prop :=
  0 < p ∧ cycleSize ν r = p ∧ crossedCycleSize ν P r = 0 ∧
  (∀ a, ¬ ν.SameCycle r a → cycleSize ν a = 3 ∧ crossedCycleSize ν P a = 2) ∧
  ∃ c : α → Bool, (∀ a, c (P72.vrot φ ν a) = c a) ∧
    (∀ a, P a ↔ c a ≠ c (φ a)) ∧ (∀ a, ν.SameCycle r a → c a = true)

variable {n : ℕ+} {T : Decorated n} {φ ν : Perm α} {P : α → Prop} {r : α}

theorem enc_face_iff (e : P72.Enc T φ ν P r) (a b : Dart n) :
    faceOf T.1 a = faceOf T.1 b ↔ ν.SameCycle (e.e a) (e.e b) := by
  rw [face_eq_iff_sameCycle]
  exact sameCycle_semiconj_iff _ _ e.e e.e.injective e.face a b

def encFaceFilterEquiv (e : P72.Enc T φ ν P r) (a : Dart n) (Q : α → Prop) :
    {b : Dart n // b ∈ (faceDarts T.1 (faceOf T.1 a)).filter (fun b => Q (e.e b))} ≃
      {b : α // ν.SameCycle (e.e a) b ∧ Q b} :=
  Equiv.subtypeEquiv e.e (by
    intro b
    simp only [Finset.mem_filter, faceDarts, Finset.mem_univ, true_and]
    rw [eq_comm, enc_face_iff e])

theorem enc_face_counts (e : P72.Enc T φ ν P r) (a : Dart n) :
    faceDegree T.1 (faceOf T.1 a) = cycleSize ν (e.e a) ∧
      crossedDegree T (faceOf T.1 a) = crossedCycleSize ν P (e.e a) := by
  constructor
  · have h := Nat.card_congr (encFaceFilterEquiv e a (fun _ => True))
    simpa only [Finset.filter_true, and_true, Nat.card_eq_fintype_card,
      Fintype.card_coe, faceDegree, cycleSize] using h
  · have h := Nat.card_congr (encFaceFilterEquiv e a P)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    unfold crossedDegree crossedCycleSize
    rw [← h]
    congr 1
    apply Finset.filter_congr
    intro b _
    exact e.crossed b

theorem enc_rotation (e : P72.Enc T φ ν P r) (a : Dart n) :
    e.e (T.1.val a) = P72.vrot φ ν (e.e a) := by
  obtain ⟨b, rfl⟩ := (faceRotation T.1.val).surjective a
  rw [P72.rot_face, e.flip, e.face]
  simp only [P72.vrot, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem abstractDisk_isDisk {p : ℕ} (e : P72.Enc T φ ν P r)
    (h : AbstractDisk p φ ν P r) : IsDisk p T := by
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · exact (enc_face_counts e (root n)).1.trans
      ((congrArg (cycleSize ν) e.root).trans h.2.1)
  · exact (enc_face_counts e (root n)).2.trans
      ((congrArg (crossedCycleSize ν P) e.root).trans h.2.2.1)
  · intro f hf
    obtain ⟨a, rfl⟩ := f.exists_rep
    have ha : ¬ ν.SameCycle r (e.e a) := by
      intro ha
      apply hf
      apply (enc_face_iff e _ _).mpr
      rw [e.root]
      exact ha.symm
    exact ⟨(enc_face_counts e a).1.trans (h.2.2.2.1 _ ha).1,
      (enc_face_counts e a).2.trans (h.2.2.2.1 _ ha).2⟩
  · obtain ⟨c, hv, hc, hb⟩ := h.2.2.2.2
    refine ⟨fun a => c (e.e a), ⟨?_, ?_⟩, ?_⟩
    · intro a
      change c (e.e (T.1.val a)) = c (e.e a)
      rw [enc_rotation e, hv]
    · intro a
      change a.1 ∈ T.2 ↔ c (e.e a) ≠ c (e.e (edgeFlip n a))
      rw [e.crossed, e.flip]
      exact hc _
    · intro a ha
      apply hb
      have hh := (enc_face_iff e _ _).mp ((Finset.mem_filter.mp ha).2).symm
      simpa only [e.root] using hh

#print axioms abstractDisk_isDisk
end CriticalFK.P73
