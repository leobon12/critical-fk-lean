import CriticalFK.P1691Way
import CriticalFK.P910Root

/-! P1691: the volume of a disk is the sum of the volumes of the pieces of one exploration (the last survivor included) and of a number
which depends on the word only. Joint law of volume, word and pieces of the root. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1691
open Equiv ST1 S03 P84 S48 F14 P480

abbrev vol (D : S08.Filling) : ℕ := diskVolume D.2

theorem brJ_volume {D C E : S08.Filling} (h : BrJ D C E) : vol D = vol C + vol E := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h ⊢
  obtain ⟨e⟩ := (brJ_iff T C.2 E.2).mp h
  have hf := P73.cycleCount_equiv (nu T) _ e.e e.face
  rw [P73.cycleCount_rotation] at hf
  change Fintype.card (Face (representative T.2.val).1.val) = _ at hf
  change Fintype.card (Face (representative T.2.val).1.val) - 1 = _
  rw [hf]; exact P73.bridgeJoin_volume C.2 E.2

theorem fcJ_volume {D C E : S08.Filling} {k : ℕ} {word : List Bool} (h : FcJ D C E word) (hk : 0 < k) (hle : k ≤ E.1 + 1)
    {w : P73.BaseRing k C.1} (hw : Reads word w) : vol D = vol E + vol C + k + C.1 := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h ⊢
  obtain ⟨e⟩ := (fcJ_iff T C.2 E.2 hk hle w word hw.1 hw.2).mp h
  have hf := P73.cycleCount_equiv (nu T) _ e.e e.face
  rw [P73.cycleCount_rotation] at hf
  change Fintype.card (Face (representative T.2.val).1.val) = _ at hf
  change Fintype.card (Face (representative T.2.val).1.val) - 1 = _
  rw [hf]; exact P73.faceRing_volume E.2 C.2 k hk hle w.val

theorem rer_volume {i : ℕ} {E E₀ : S08.Filling} (h : Rer i E E₀) : vol E = vol E₀ := by
  obtain ⟨r, hr⟩ := h
  have h := rer_iso hr
  obtain ⟨k, D⟩ := E
  obtain ⟨k', E⟩ := E₀
  obtain rfl : k = k' := hr.1
  rcases D with u | D <;> rcases E with v | E
  · rfl
  · exact (Nat.ne_of_gt E.2.property.1 u.2).elim
  · exact (Nat.ne_of_gt D.2.property.1 v.2).elim
  · have hc : 2 * (D.1 : ℕ) = 2 * (E.1 : ℕ) := by
      have := Fintype.card_congr (show Dart D.1 ≃ Dart E.1 from r)
      simpa [Dart, Nat.mul_comm] using this
    have hv := P73.disk_volume_perimeter (.inr D : Disk k)
    have hv' := P73.disk_volume_perimeter (.inr E : Disk k)
    have he : P73.diskEdges (.inr D : Disk k) = D.1 := rfl
    have he' : P73.diskEdges (.inr E : Disk k) = E.1 := rfl
    change diskVolume (.inr D : Disk k) = diskVolume (.inr E : Disk k)
    omega

/-- Triangles which one step opens. -/
def opened : Step → ℕ
  | .bridge _ _ => 0
  | .face _ runs => runs.length + runs.sum

theorem attach_volume {D C E : S08.Filling} {a : Step} (h : FAttach D a C E) : vol D = opened a + vol C + vol E := by
  rcases a with ⟨_ | _, j⟩ | ⟨t, runs⟩
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_left D C E j).mp h
    rw [brJ_volume h4, rer_volume h2, opened]; omega
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_right D C E j).mp h
    rw [brJ_volume h4, rer_volume h2, opened]; omega
  · obtain ⟨h0, h1, E₀, h2, h3, h4⟩ := (fatt_face D C E t runs).mp h
    obtain ⟨w, hw⟩ := reads_runs t runs h0 C.1 h1
    rw [fcJ_volume h4 h0 (h4.bound h3) hw, rer_volume h2, opened, h1]; omega

theorem full_volume {κ : ℕ → Side} {D : S08.Filling} {b : S08.SideLengths} {w : List Step} {l : List S08.Filling} (h : Full κ D b w l) :
    vol D = (w.map opened).sum + (l.map vol).sum ∧ l.length = w.length + 1 := by
  induction w generalizing κ D b l with
  | nil => obtain ⟨-, rfl, -⟩ := h; simp
  | cons a w ih =>
    obtain ⟨C, l', E, c, rfl, -, -, -, h4, h5⟩ := h
    obtain ⟨h6, h7⟩ := ih h5
    refine ⟨?_, by simp [h7]⟩
    rw [attach_volume h4, h6]
    simp only [List.map_cons, List.sum_cons]; omega

/-- The volume read from word and pieces. -/
def total (w : List Step) (f : ℕ → S08.Filling) : ℕ := (w.map opened).sum + ∑ i ∈ Finset.range (w.length + 1), vol (f i)

theorem sum_seq (l : List S08.Filling) : ∑ i ∈ Finset.range l.length, vol (seqOf l i) = (l.map vol).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    rfl

theorem total_seq {w : List Step} {l : List S08.Filling} (h : l.length = w.length + 1) :
    total w (seqOf l) = (w.map opened).sum + (l.map vol).sum := by
  unfold total
  rw [← h, sum_seq]

end CriticalFK.P1691
