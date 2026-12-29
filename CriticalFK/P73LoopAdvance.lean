import CriticalFK.P73TriangleMate
import CriticalFK.P73LoopSeparation

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem bool_eq_not_of_ne {b c : Bool} (h : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

theorem crossedFlip_color {c : Dart n → Bool} (hc : IsColoring T c) (a : CrossedDart T) :
    c (crossedFlip T a).val = !(c a.val) :=
  bool_eq_not_of_ne ((hc.2 a.val).mp a.property).symm

theorem triangleMate_color_eq (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : CrossedDart T) : c (triangleMate h a).val = !(c a.val) :=
  bool_eq_not_of_ne (triangleMate_color h hc a)

def loopAdvance (h : IsDisk p T) : Perm (CrossedDart T) := crossedFlip T * triangleMatePerm h

theorem loopAdvance_apply (h : IsDisk p T) (a : CrossedDart T) :
    loopAdvance h a = crossedFlip T (triangleMate h a) := rfl

theorem loopAdvance_mate (h : IsDisk p T) (a : CrossedDart T) :
    loopAdvance h (triangleMate h a) = crossedFlip T a := by
  rw [loopAdvance_apply, triangleMate_involutive h]

theorem loopAdvance_color (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : CrossedDart T) : c (loopAdvance h a).val = c a.val := by
  rw [loopAdvance_apply, crossedFlip_color hc, triangleMate_color_eq h hc, Bool.not_not]

theorem loop_mate_reachable (h : IsDisk p T) (a : CrossedDart T) :
    (loopGraph T).Reachable a (triangleMate h a) := by
  exact Adj.reachable ⟨(triangleMate_ne h a).symm, Or.inl (Or.inl (triangleMate_face h a).symm)⟩

theorem loop_flip_reachable (a : CrossedDart T) : (loopGraph T).Reachable a (crossedFlip T a) := by
  exact Adj.reachable ⟨fun h => edgeFlip_ne' a.val (congrArg Subtype.val h).symm,
    Or.inl (Or.inr rfl)⟩

theorem loopAdvance_reachable (h : IsDisk p T) (a : CrossedDart T) :
    (loopGraph T).Reachable a (loopAdvance h a) :=
  (loop_mate_reachable h a).trans (loop_flip_reachable (triangleMate h a))

theorem loopAdvance_sameLoop (h : IsDisk p T) {a b : CrossedDart T}
    (hab : (loopAdvance h).SameCycle a b) :
    (loopGraph T).connectedComponentMk a = (loopGraph T).connectedComponentMk b := by
  apply cycle_invariant (loopAdvance h) (loopGraph T).connectedComponentMk _ hab
  intro x
  exact (ConnectedComponent.eq.mpr (loopAdvance_reachable h x)).symm

def blueProjection (h : IsDisk p T) (c : Dart n → Bool) (a : CrossedDart T) : CrossedDart T :=
  if c a.val = true then a else triangleMate h a

theorem blueProjection_mate (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : CrossedDart T) : blueProjection h c (triangleMate h a) = blueProjection h c a := by
  have he := triangleMate_color_eq h hc a
  cases ha : c a.val <;>
    simp [blueProjection, he, ha, triangleMate_involutive h a]

theorem blueProjection_flip_cycle (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : CrossedDart T) : cycleClass (loopAdvance h) (blueProjection h c (crossedFlip T a)) =
      cycleClass (loopAdvance h) (blueProjection h c a) := by
  have he := crossedFlip_color hc a
  cases ha : c a.val
  · simp only [blueProjection, ha, he, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    exact (loopAdvance_mate h a) ▸ cycleClass_step (loopAdvance h) (triangleMate h a)
  · simp only [blueProjection, ha, he, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    have ht : loopAdvance h (triangleMate h (crossedFlip T a)) = a := by
      rw [loopAdvance_mate, crossedFlip_involutive]
    exact ((congrArg (cycleClass (loopAdvance h)) ht).symm.trans
      (cycleClass_step (loopAdvance h) (triangleMate h (crossedFlip T a)))).symm

theorem loopAdvance_blue_cycle (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a b : CrossedDart T) (ha : c a.val = true) (hb : c b.val = true)
    (hab : (loopGraph T).connectedComponentMk a = (loopGraph T).connectedComponentMk b) :
    (loopAdvance h).SameCycle a b := by
  have hh : cycleClass (loopAdvance h) (blueProjection h c a) =
      cycleClass (loopAdvance h) (blueProjection h c b) := by
    apply graph_invariant (loopGraph T) (fun x => cycleClass (loopAdvance h) (blueProjection h c x)) _
      (ConnectedComponent.eq.mp hab)
    intro x y hxy
    have hf : ∀ x y : CrossedDart T, faceOf T.1 x.val = faceOf T.1 y.val →
        blueProjection h c x = blueProjection h c y := by
      intro x y hface
      rcases (triangle_face_eq_iff h x y).mp hface with rfl | rfl
      · rfl
      · exact (blueProjection_mate h hc x).symm
    rcases hxy.2 with (hface | hflip) | (hface | hflip)
    · exact congrArg _ (hf x y hface)
    · have hy : crossedFlip T x = y := Subtype.ext hflip
      rw [← hy]
      exact (blueProjection_flip_cycle h hc x).symm
    · exact congrArg _ (hf y x hface).symm
    · have hx : crossedFlip T y = x := Subtype.ext hflip
      rw [← hx]
      exact blueProjection_flip_cycle h hc y
  simp only [blueProjection, ha, hb, if_true] at hh
  exact (cycleClass_eq_iff _ _ _).mp hh

abbrev BlueCrossed (T : Decorated n) (c : Dart n → Bool) := {a : CrossedDart T // c a.val = true}

def loopBluePerm (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c) :
    Perm (BlueCrossed T c) := (loopAdvance h).subtypePerm
      (fun a => by rw [loopAdvance_color h hc])

theorem loopBlue_sameCycle (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a b : BlueCrossed T c) : (loopBluePerm h hc).SameCycle a b ↔
      (loopGraph T).connectedComponentMk a.val = (loopGraph T).connectedComponentMk b.val := by
  change ((loopAdvance h).subtypePerm _).SameCycle a b ↔ _
  rw [Perm.sameCycle_subtypePerm]
  exact ⟨loopAdvance_sameLoop h,
    loopAdvance_blue_cycle h hc a.val b.val a.property b.property⟩

def loopOrbitEquiv (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (a : BlueCrossed T c) : Fin (Function.minimalPeriod (loopBluePerm h hc) a) ≃
      {b : BlueCrossed T c // (loopGraph T).connectedComponentMk a.val =
        (loopGraph T).connectedComponentMk b.val} :=
  (permOrbitEquiv (loopBluePerm h hc) a).trans
    (Equiv.subtypeEquivRight (fun b => loopBlue_sameCycle h hc a b))

#print axioms loopAdvance_blue_cycle
#print axioms loopOrbitEquiv
end CriticalFK.P73
