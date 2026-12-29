import CriticalFK.P73ChordShape
import CriticalFK.P73RingPreserved

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84

variable {s l : ℕ} (D : Disk s) (E : Disk l) (k : ℕ) (hk : 0 < k) (hle : k ≤ s + 1)

abbrev FaceOuter := ChordDart D ⊕ DiskDart E

def faceOuterFlip : Perm (FaceOuter D E) := sumCongr (chordFlip D) (dA E)
def faceOuterPerm : Perm (FaceOuter D E) := sumCongr (chordFace D k) (dP E)
def faceOuterCrossed : FaceOuter D E → Prop := Sum.elim (chordCrossed D) (diskCrossed E)
def faceBlueList (n : ℕ) : FaceOuter D E := .inl ((chordFace D k)^[n] (.inr ()))

include hk hle in
theorem face_lists : ∃ γ : ℕ → FaceOuter D E,
    Lists k l (faceOuterPerm D E k) (faceBlueList D E k) γ ∧
      (0 < l → ∀ n, (boundaryDart E n).map Sum.inr = some (γ n)) := by
  have hp := (chordFace_periods D k hk hle).2
  have hbper : ∀ n, faceBlueList D E k (n+k) = faceBlueList D E k n := by
    intro n
    unfold faceBlueList
    rw [Function.iterate_add_apply]
    have h := Function.iterate_minimalPeriod (f := chordFace D k) (x := Sum.inr ())
    rw [hp] at h
    rw [h]
  have hbinj : ∀ n < k, ∀ n' < k, faceBlueList D E k n = faceBlueList D E k n' → n = n' := by
    intro n hn n' hn' h
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa only [Set.mem_Iio, hp] using hn)
      (by simpa only [Set.mem_Iio, hp] using hn') (Sum.inl.inj h)
  have hbstep : ∀ n, faceOuterPerm D E k (faceBlueList D E k n) = faceBlueList D E k (n+1) := by
    intro n
    exact congrArg Sum.inl (Function.iterate_succ_apply' _ _ _).symm
  rcases disk_cases E with ⟨hzero, hempty⟩ | ⟨r, c, h, hbd⟩
  · refine ⟨fun _ => .inl (.inr ()), ⟨fun _ => hbstep, hbper, ?_, hbinj,
      ?_, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
    · intro he; omega
    · intro hl; omega
    · intro n hn; omega
    · intro _ hl; omega
    · intro hl; omega
  · refine ⟨fun n => .inr ((dP E)^[n] r), ⟨fun _ => hbstep, hbper, ?_, hbinj,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro he; omega
    · intro _ n
      exact congrArg Sum.inr (Function.iterate_succ_apply' _ _ _).symm
    · intro n
      rw [Function.iterate_add_apply]
      have hp' := Function.iterate_minimalPeriod (f := dP E) (x := r)
      rw [h.per] at hp'
      rw [hp']
    · intro he; have := h.pos; omega
    · intro n hn n' hn' he
      exact Function.iterate_injOn_Iio_minimalPeriod (by simpa only [Set.mem_Iio, h.per] using hn)
        (by simpa only [Set.mem_Iio, h.per] using hn') (Sum.inr.inj he)
    · intro _ _ n m
      exact Sum.inl_ne_inr
    · intro _ n
      rw [hbd]
      rfl

def faceRedList : ℕ → FaceOuter D E := (face_lists D E k hk hle).choose

theorem face_lists_spec : Lists k l (faceOuterPerm D E k) (faceBlueList D E k)
    (faceRedList D E k hk hle) := (face_lists D E k hk hle).choose_spec.1

theorem face_red_boundary (hl : 0 < l) (n : ℕ) :
    (boundaryDart E n).map Sum.inr = some (faceRedList D E k hk hle n) :=
  (face_lists D E k hk hle).choose_spec.2 hl n

def faceRing (w : RingWord k l) : RingData (FaceOuter D E) (Fin (k+l)) :=
  wordRing w (faceOuterFlip D E) (faceOuterPerm D E k)
    (faceBlueList D E k) (faceRedList D E k hk hle) (face_lists_spec D E k hk hle)

theorem faceRing_blue (w : RingWord k l) (i : Fin (k+l)) (hi : w.val i = true) :
    (faceRing D E k hk hle w).base i =
      .inl ((chordFace D k)^[rk w.val i.val true] (.inr ())) := by
  simp only [faceRing, wordRing, hi, ↓reduceIte, faceBlueList]

theorem faceRing_red (w : RingWord k l) (i : Fin (k+l)) (hi : w.val i = false) :
    ∃ n d, boundaryDart E n = some d ∧ (faceRing D E k hk hle w).base i = .inr d := by
  have hl : 0 < l := (Nat.zero_le _).trans_lt (rk_lt w i false hi)
  have h := face_red_boundary D E k hk hle hl ((l - rk w.val i.val false) % l)
  rw [Option.map_eq_some_iff] at h
  obtain ⟨d, hd, he⟩ := h
  refine ⟨_, d, hd, ?_⟩
  simp only [faceRing, wordRing, hi, Bool.false_eq_true, ↓reduceIte]
  exact he.symm

theorem faceRing_first (w : BaseRing k l) (i : Fin (k+l)) (hi : i.val = 0) :
    (faceRing D E k hk hle w.val).base i = .inl (.inr ()) := by
  rw [faceRing_blue D E k hk hle w.val i (w.property i hi), hi, rk_zero]
  rfl

#print axioms face_lists
#print axioms faceRing_first
end CriticalFK.P73
