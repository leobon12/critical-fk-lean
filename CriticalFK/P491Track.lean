import CriticalFK.P491RFace
import CriticalFK.P491RBridge
import CriticalFK.P491AttachEmbedding
import CriticalFK.P165Walk

/-! Survivors and side lengths along a finite run. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.R
open S03 Function I01 S08 S48 F14

variable {D : Filling}

structure Track (D : Filling) (T : Piece D) (b : SideLengths) (w : List Step) (l : List (Piece D))
    (c : ℕ → SideLengths) (E : ℕ → Piece D) : Prop where
  start : E 0 = T
  len0 : c 0 = b
  run : ∀ i ≤ w.length, Run D T b (w.take i) (l.take i ++ [E i])
  per : ∀ i ≤ w.length, (E i).filling.1 = (c i).perimeter
  last : l[w.length]? = some (E w.length)
  length : l.length = w.length + 1
  step : ∀ i (h : i < w.length), ∃ C E' : Piece (E i).filling, l[i]? = some ((E i).under C) ∧
    E (i+1) = (E i).under E' ∧ lengthStep (c i) w[i] = some (c (i+1)) ∧ C.filling.1 = w[i].child ∧
      Attach (E i).filling w[i] C E'

theorem exists_track {T : Piece D} {b : SideLengths} {w : List Step} {l : List (Piece D)} (h : Run D T b w l) :
    ∃ c E, Track D T b w l c E := by
  induction h with
  | stop E b h =>
    refine ⟨fun _ => b, fun _ => E, rfl, rfl, fun i hi => ?_, fun _ _ => h, rfl, rfl, fun i hi => absurd hi (by simp)⟩
    obtain rfl : i = 0 := by simpa using hi
    exact Run.stop E b h
  | step T b c a w l C E hT hc hC h hr ih =>
    obtain ⟨c', E', h'⟩ := ih
    refine ⟨fun i => i.casesOn b c', fun i => i.casesOn T E', rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · simpa using Run.stop T b hT
      · have := h'.run i (by simpa using hi)
        exact Run.step T b c a _ _ C E hT hc hC h this
    · rintro (_ | i) hi
      · exact hT
      · exact h'.per i (by simpa using hi)
    · simpa using h'.last
    · simpa using h'.length
    · rintro (_ | i) hi
      · refine ⟨C, E, rfl, h'.start, ?_, hC, h⟩
        change lengthStep b a = some (c' 0)
        rw [h'.len0]; exact hc
      · exact h'.step i (by simpa using hi)

section
variable {T : Piece D} {b : SideLengths} {w : List Step} {l : List (Piece D)} {c : ℕ → SideLengths} {E : ℕ → Piece D}

theorem Track.lens (h : Track D T b w l c E) {i : ℕ} (hi : i ≤ w.length) :
    beforeLengths b (asSequence w) i = some (c i) := by
  induction i with
  | zero => rw [h.len0]; rfl
  | succ i ih =>
    obtain ⟨C, E', -, -, h1, -⟩ := h.step i hi
    rw [P165.before_succ, ih (by omega)]
    have : asSequence w i = some w[i] := List.getElem?_eq_getElem hi
    simp only [Option.bind_some, this, h1]

theorem lens_le {i : ℕ} {c₁ : SideLengths} (h : beforeLengths b (asSequence w) i = some c₁) : i ≤ w.length := by
  by_contra hlt
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [P165.before_succ, show asSequence w j = none from List.getElem?_eq_none (by omega)] at h
  simp at h

theorem dart_cast {P Q : Piece D} (e : P = Q) (y : DiskDart P.filling.2) : ∃ y', P.dart y = Q.dart y' := by
  subst e; exact ⟨y, rfl⟩

/-- Survivors contain all later pieces. -/
theorem Track.later (h : Track D T b w l c E) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    (∀ a, ∃ x, (E j).dart a = (E i).dart x) ∧ ∀ P, l[j]? = some P → ∀ a, ∃ x, P.dart a = (E i).dart x := by
  have h1 : ∀ a, ∃ x, (E j).dart a = (E i).dart x := by
    induction j, hij using Nat.le_induction with
    | base => exact fun a => ⟨a, rfl⟩
    | succ j hij ih =>
      obtain ⟨C, E', -, h1, -⟩ := h.step j hj
      rw [h1]; exact fun a => ih (by omega) (E'.dart a)
  refine ⟨h1, fun P hP a => ?_⟩
  rcases Nat.lt_or_ge j w.length with h2 | h2
  · obtain ⟨C, E', h3, -⟩ := h.step j h2
    obtain rfl := Option.some.inj (hP.symm.trans h3)
    exact h1 (C.dart a)
  · obtain rfl : j = w.length := le_antisymm hj h2
    obtain rfl := Option.some.inj (hP.symm.trans h.last)
    exact h1 a

end
end CriticalFK.P491.R
