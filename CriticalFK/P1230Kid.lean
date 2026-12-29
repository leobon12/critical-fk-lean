import CriticalFK.P1230Path
import CriticalFK.P909Data

/-! P1230: the rim of a child of the limit root, in terms of heights. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open S48 S07 P660 P909

variable {v : CornerPath} {s : Option (ℝ × ℝ)} {i : ℕ}

/-- Height of the position `m` of the root rim, on the side `a`. -/
def height (v : CornerPath) (a : Side) (m : ℝ) : ℝ :=
  match a with | .left => sidePath v .left 0 - m | .right => m - sidePath v .left 0

/-- What the start window leaves on the side `a`. -/
def room (s : Option (ℝ × ℝ)) (v : CornerPath) (a : Side) : ℝ :=
  match a with | .left => sidePath v .left 0 - (startRim s).lo | .right => (startRim s).hi - sidePath v .left 0

/-- The old heights which are left before the time `t`. -/
def top (s : Option (ℝ × ℝ)) (v : CornerPath) (a : Side) (t : ℝ≥0) : ℝ := min (room s v a) (lowest v a t)

/-- The window which the child cut off at `(t, a)` inherits. -/
def share (s : Option (ℝ × ℝ)) (v : CornerPath) (a : Side) (t : ℝ≥0) : ℝ × ℝ :=
  let r := (top s v a t - sidePath v a t) / |sideJump v a t|
  match a with | .left => (1 - r, 1) | .right => (0, r)

theorem start_std (s : Option (ℝ × ℝ)) : (startRim s).birth = [] ∧ (startRim s).origin = 0 ∧ (startRim s).rate = 1 := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

theorem kid_rim (hp : P908.Plain v) : kid s v i = P908.toCoord ((startRim s).child v i [i]) :=
  (P908.child_eq hp.1 hp.2 _ i [i]).symm

theorem kid_pos (hp : P908.Plain v) {j : ℝ≥0 × Side} (hj : jumpEnumeration v (bySize v i) = some j) (h : 0 < sideJump v j.2 j.1) :
    ¬ Inherits s v i := by
  have : (startRim s).child v i [i] = Rim.whole [i] := by unfold Rim.child; rw [hj]; exact ite_eq_left h
  unfold Inherits
  rw [kid_rim hp, this]
  simp [P908.toCoord, Rim.whole]

theorem kid_neg (hp : P908.Plain v) {t : ℝ≥0} {a : Side} (hj : jumpEnumeration v (bySize v i) = some (t, a)) (h : sideJump v a t < 0)
    (hL : sidePath v .left 0 ∈ Ioo (startRim s).lo (startRim s).hi) :
    (Inherits s v i ↔ sidePath v a t < top s v a t) ∧ (sidePath v a t < top s v a t →
      (∀ m, m ∈ Ioo (kid s v i).2.1 (kid s v i).2.2.1 ↔ sidePath v a t < height v a m ∧ height v a m < top s v a t) ∧
      toStart (kidStart s v i) = some (share s v a t)) := by
  obtain ⟨b1, b2, b3⟩ := start_std s
  have hJ : 0 < |sideJump v a t| := abs_pos.2 h.ne
  have hJe : |sideJump v a t| = sideLeft v a t - sidePath v a t := by rw [abs_of_neg h, sideJump]; ring
  have h0 := hp.1 a t
  have hch : (startRim s).child v i [i] = (startRim s).pass v t a [i] := by
    unfold Rim.child; rw [hj]; exact ite_eq_right (not_lt.2 h.le)
  have hback : ∀ q, (startRim s).back q = q := fun q => by simp [Rim.back, b2, b3]
  have hl0 : 0 ≤ lowest v a t := Real.sInf_nonneg (by rintro _ ⟨r, -, rfl⟩; exact hp.1 a r)
  -- the two ends and the pinch
  obtain ⟨lo, hi, o, hpass, hiff, hmem, hlo, hhi⟩ : ∃ lo hi o : ℝ, ((startRim s).pass v t a [i] =
      if lo < hi then ⟨[], lo, hi, o, 1 / |sideJump v a t|⟩ else Rim.whole [i]) ∧ (lo < hi ↔ sidePath v a t < top s v a t) ∧
      (∀ m, m ∈ Ioo lo hi ↔ sidePath v a t < height v a m ∧ height v a m < top s v a t) ∧
      (lo - o) * (1 / |sideJump v a t|) = (share s v a t).1 ∧ (hi - o) * (1 / |sideJump v a t|) = (share s v a t).2 := by
    cases a
    · refine ⟨max (startRim s).lo (sidePath v .left 0 - lowest v .left t), min (startRim s).hi (sidePath v .left 0 - sidePath v .left t),
        sidePath v .left 0 - sideLeft v .left t, ?_, ?_, ?_, ?_, ?_⟩
      · unfold Rim.pass; simp only [hback, b1, b3]
      · simp only [top, room, max_lt_iff, lt_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; constructor <;> linarith
        · rintro ⟨h1, h2⟩; refine ⟨⟨hL.1.trans hL.2, by linarith [hL.2]⟩, by linarith [hL.2], by linarith⟩
      · intro m
        simp only [top, room, height, mem_Ioo, max_lt_iff, lt_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩; refine ⟨⟨by linarith, by linarith⟩, by linarith [hL.2], by linarith⟩
      · have : max (startRim s).lo (sidePath v .left 0 - lowest v .left t) = sidePath v .left 0 - top s v .left t := by
          simp only [top, room]
          rcases le_total (startRim s).lo (sidePath v .left 0 - lowest v .left t) with h1 | h1
          · rw [max_eq_right h1, min_eq_right (by linarith)]
          · rw [max_eq_left h1, min_eq_left (by linarith)]; ring
        rw [this]
        simp only [share]
        field_simp
        rw [hJe]; ring
      · rw [min_eq_right (by linarith [hL.2])]
        simp only [share]
        field_simp
        rw [hJe]; ring
    · refine ⟨max (startRim s).lo (sidePath v .left 0 + sidePath v .right t), min (startRim s).hi (sidePath v .left 0 + lowest v .right t),
        sidePath v .left 0 + sidePath v .right t, ?_, ?_, ?_, ?_, ?_⟩
      · unfold Rim.pass; simp only [hback, b1, b3]
      · simp only [top, room, max_lt_iff, lt_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; constructor <;> linarith
        · rintro ⟨h1, h2⟩; refine ⟨⟨hL.1.trans hL.2, by linarith⟩, by linarith [hL.1], by linarith⟩
      · intro m
        simp only [top, room, height, mem_Ioo, max_lt_iff, lt_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩; refine ⟨⟨by linarith [hL.1], by linarith⟩, by linarith, by linarith⟩
      · rw [max_eq_right (by linarith [hL.1])]
        simp [share]
      · have : min (startRim s).hi (sidePath v .left 0 + lowest v .right t) = sidePath v .left 0 + top s v .right t := by
          simp only [top, room]
          rcases le_total (startRim s).hi (sidePath v .left 0 + lowest v .right t) with h1 | h1
          · rw [min_eq_left h1, min_eq_left (by linarith)]; ring
          · rw [min_eq_right h1, min_eq_right (by linarith)]
        rw [this]
        simp only [share]
        field_simp
        ring
  have hk := kid_rim (s := s) (i := i) hp
  rw [hch, hpass] at hk
  by_cases hc : lo < hi
  · rw [ite_eq_left hc] at hk
    have hI : Inherits s v i := by unfold Inherits; rw [hk]; rfl
    refine ⟨iff_of_true hI (hiff.1 hc), fun _ => ⟨fun m => by rw [hk]; exact hmem m, ?_⟩⟩
    unfold kidStart toStart
    simp only [hI, decide_true, ite_true, hk]
    exact congrArg some (Prod.ext hlo hhi)
  · rw [ite_eq_right hc] at hk
    have hI : ¬ Inherits s v i := by unfold Inherits; rw [hk]; simp [P908.toCoord, Rim.whole]
    exact ⟨iff_of_false hI fun h => hc (hiff.2 h), fun h => absurd (hiff.2 h) hc⟩

end CriticalFK.P1230
