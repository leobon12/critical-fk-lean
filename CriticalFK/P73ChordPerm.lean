import CriticalFK.P73SplitFace

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {s : ℕ} (D : Disk s)

abbrev ChordDart := CapDart D ⊕ Unit

def chordRotation (k : ℕ) : Perm (ChordDart D) :=
  pointInsert (capRotation D) ((capFace D)^[k] (.inr ()))

def chordFlip : Perm (ChordDart D) :=
  sumCongr (capFlip D) (Equiv.refl Unit) *
    @swap (ChordDart D) (Classical.decEq _) (.inl (.inr ())) (.inr ())

def chordFace (k : ℕ) : Perm (ChordDart D) := (chordRotation D k)⁻¹ * chordFlip D

def chordCrossed : ChordDart D → Prop := capPredicate (capCrossed D)

theorem chordFlip_old (a : DiskDart D) :
    chordFlip D (.inl (.inl a)) = .inl (.inl (diskFlipPerm D a)) := by
  simp [chordFlip, swap_apply_of_ne_of_ne, capFlip]

theorem chordFlip_root : chordFlip D (.inl (.inr ())) = .inr () := by
  simp [chordFlip]

theorem chordFlip_new : chordFlip D (.inr ()) = .inl (.inr ()) := by
  simp [chordFlip, capFlip_new]

theorem chordFlip_involutive : Function.Involutive (chordFlip D) := by
  rintro ((a | ⟨⟩) | ⟨⟩)
  · rw [chordFlip_old, chordFlip_old]
    exact congrArg Sum.inl (capFlip_involutive D (.inl a))
  · rw [chordFlip_root, chordFlip_new]
  · rw [chordFlip_new, chordFlip_root]

theorem chordFlip_ne (a : ChordDart D) : chordFlip D a ≠ a := by
  rcases a with (a | ⟨⟩) | ⟨⟩
  · rw [chordFlip_old]
    intro h
    exact Sum.inl_ne_inr ((capFlip_fixed_iff D _).mp (Sum.inl.inj h))
  · rw [chordFlip_root]; exact Sum.inr_ne_inl
  · rw [chordFlip_new]; exact Sum.inl_ne_inr

theorem chordFace_eq (k : ℕ) : chordFace D k = splitFace (capFace D) (.inr ()) k := by
  unfold chordFace chordFlip chordRotation splitFace
  rw [← mul_assoc, pointInsert_inv_mul]
  rfl

theorem chordFace_periods (k : ℕ) (hk : 0 < k) (hle : k ≤ s + 1) :
    Function.minimalPeriod (chordFace D k) (.inl (.inr ())) = s + 2 - k ∧
      Function.minimalPeriod (chordFace D k) (.inr ()) = k := by
  have hp : Function.minimalPeriod (capFace D) (.inr ()) = s + 1 := by
    rw [← cycleSize_eq_period, capFace_root_size]
  rw [chordFace_eq]
  simpa only [hp, Nat.add_assoc] using
    splitFace_periods (capFace D) (.inr ()) k hk (hp ▸ hle)

theorem chordFace_separate (k : ℕ) (hk : 0 < k) (hle : k ≤ s + 1) :
    ¬ (chordFace D k).SameCycle (.inl (.inr ())) (.inr ()) := by
  rw [chordFace_eq]
  exact splitFace_separate _ _ _ hk (by rw [← cycleSize_eq_period, capFace_root_size]; exact hle)

theorem chordFace_count (k : ℕ) (hk : 0 < k) (hle : k ≤ s + 1) :
    cycleCount (chordFace D k) = diskVolume D + 2 := by
  rw [chordFace_eq, splitFace_count _ _ _ hk
    (by rw [← cycleSize_eq_period, capFace_root_size]; exact hle), cap_face_count]

theorem chord_euler (k : ℕ) (hk : 0 < k) (hle : k ≤ s + 1) :
    cycleCount (chordRotation D k) + cycleCount (chordFace D k) = diskEdges D + 3 := by
  rw [chordRotation, cycleCount_pointInsert, chordFace_count D k hk hle]
  have h := cap_euler D
  rw [cap_face_count] at h
  omega

theorem chord_card : Fintype.card (ChordDart D) = 2 * (diskEdges D + 1) := by
  have h : Nat.card (CapDart D) = 2 * diskEdges D + 1 := by
    letI : Fintype (DiskDart D) := diskDartFintype D
    exact Nat.card_eq_fintype_card.trans (capDart_card D)
  calc
    Fintype.card (ChordDart D) = Nat.card (ChordDart D) := Nat.card_eq_fintype_card.symm
    _ = Nat.card (CapDart D) + Nat.card Unit := Nat.card_sum
    _ = 2 * (diskEdges D + 1) := by rw [h]; simp; omega

#print axioms chordFace_periods
#print axioms chord_euler
end CriticalFK.P73
