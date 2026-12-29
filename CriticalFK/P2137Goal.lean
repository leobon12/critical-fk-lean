import CriticalFK.P1860Visit
import CriticalFK.P2067Defs

/-! P2137, part 1: the visits below ANY fresh caller b (P1860 does it for the blue root). The route of the last piece which keeps the list of b runs to the target n of b (`goal_of`), and the target n lies on the rim
of b at the place of its label (`label_point`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2137
open K13 I01 P1153 P1860
open P560 (LabelFine labelAt Present Inherits sourceOf)
open P1823 (IsRest SignAt)

variable {D : Data} {V : S12.Address → Visit} {t : S12.PrimaryInput}

/-- The caller at b has its own list. -/
def Own (t : S12.PrimaryInput) (b : S12.Address) : Prop := b = [] ∨ b = [0] ∨ SignAt t b

/-- What the visit of such a caller looks like. -/
structure Newborn (W : Visit) : Prop where
  fresh : W.fresh = true
  start : W.start = 0
  goal : W.goal = 0
  circle : W.touch ∈ S04.boundaryCircle

theorem newborn_of {σ : Slice} {W : Visit} {n p u z} (h : W.Enters σ n p u z) : Newborn W := ⟨h.fresh, h.start, h.goal, h.circle⟩

theorem newborn (T : Tour D V t) {b : S12.Address} (hb : Own t b) : Newborn (V b) := by
  rcases P1311.address_cases b with rfl | rfl | ⟨a, k, rfl⟩
  · exact newborn_of T.tour.blue
  · exact newborn_of T.tour.red
  have hs : SignAt t (P873.child a k) := by
    rcases hb with h | h | h
    · exact absurd ((List.append_nil _).trans h) (P1848.child_ne a [] k).1
    · exact absurd ((List.append_nil _).trans h) (P1848.child_ne a [] k).2
    · exact h
  obtain ⟨p, h1, h2⟩ := T.node (P873.child a k)
  have hp : (V (P873.child a k)).positive = true := by
    unfold SignAt at hs
    rw [h1] at hs
    exact (Prod.mk.inj h2.sign).1.symm.trans hs
  obtain ⟨j, -, c, -, h⟩ := T.cut a k
  dsimp only at h
  split_ifs at h with h3 h4
  · obtain ⟨n, -, he⟩ := h; exact newborn_of he
  · rw [h] at hp; cases hp
  · obtain ⟨n, -, he⟩ := h; exact newborn_of he

/-- Pieces which keep the list keep the caller. -/
theorem chain (T : Tour D V t) (hL : LabelFine t) (h0 : ¬ Inherits t [0]) (b : S12.Address) (l : List ℕ)
    (h : ∀ d', b <+: d' → d' <+: b ++ l → d' ≠ b → Inherits t d') : (V (b ++ l)).caller = (V b).caller ∧ (l ≠ [] → (V (b ++ l)).fresh = false) := by
  induction l using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact ⟨rfl, fun h => absurd rfl h⟩
  | append_singleton l k ih =>
    have h1 := ih fun d' q1 q2 q3 => h d' q1 (q2.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _)) q3
    have h2 := h (b ++ (l ++ [k])) (List.prefix_append _ _) List.prefix_rfl (by simp)
    obtain ⟨i, e⟩ : ∃ i, b ++ (l ++ [k]) = P873.child (b ++ l) i := by
      by_cases hl : b ++ l = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hl
        cases k with
        | zero => exact absurd h2 h0
        | succ k => exact ⟨k, rfl⟩
      · exact ⟨k, by unfold P873.child; rw [ite_eq_right hl, List.append_assoc]⟩
    rw [e] at h2 ⊢
    obtain ⟨h3, h4⟩ := T.inherits hL h2
    exact ⟨h4.trans h1.1, fun _ => h3⟩

/-- **The route of the last piece runs to the target n.** (`P1860.Tour.rest_goal` for every b.) -/
theorem goal_of (T : Tour D V t) (hL : LabelFine t) (h0 : ¬ Inherits t [0]) {b : S12.Address} (hb : Own t b) {n : ℕ} {d : S12.Address} (hd : IsRest t b n d)
    (hp : 0 < P594.perimOf (t d))
    (h1 : ∃ z : ℤ, labelAt t d n * P594.perimOf (t d) - (sourceOf (t d) * P594.perimOf (t d) + P560.leftOf (t d)) = z * P594.perimOf (t d)) :
    (V d).caller = (V b).caller ∧ (V d).goal = n := by
  obtain ⟨⟨l, rfl⟩, h2, h3, h4⟩ := hd
  have N := newborn T hb
  obtain ⟨h5, h6⟩ := chain T hL h0 b l h2
  refine ⟨h5, ?_⟩
  rcases eq_or_ne l [] with rfl | hne
  · rw [List.append_nil] at h4 ⊢
    rw [N.goal]
    by_contra hn
    refine h4 0 (Nat.pos_of_ne_zero (Ne.symm hn)) ?_
    unfold Present
    rw [T.label]
    exact fresh_present (T.nice _) N.fresh N.start N.circle 0
  · have hs : (V (b ++ l)).sourceNumber D.1 = 0 := by
      unfold Visit.sourceNumber; rw [h6 hne]; rfl
    unfold Present at h3
    rw [T.label] at h3 h1
    rw [T.source, T.left, T.perim, hs, zero_mul, zero_add] at h1
    rw [T.perim] at hp
    exact goal_eq (T.nice _) hs hp h3 h1

/-- The rim of the caller b by length, counterclockwise from the point where it was touched. -/
def rimAt (D : Data) (V : S12.Address → Visit) (b : S12.Address) (c : ℝ) : ST1.Sphere :=
  (quantum D.1 (V b).caller).embed (S04.boundaryLabel (rim D.1 (V b).caller) (V b).touch c)

theorem rim_continuous (T : Tour D V t) {b : S12.Address} (hb : Own t b) : Continuous (rimAt D V b) := by
  obtain ⟨s, hs0, H⟩ := (T.nice b).disk
  exact (quantum D.1 (V b).caller).continuous_embed.comp (P91.label_cont hs0 H (newborn T hb).circle)

/-- **The target n of b lies at the place of its label.** -/
theorem label_point (T : Tour D V t) {b : S12.Address} (hb : Own t b) (n : ℕ) :
    rimAt D V b (labelAt t b n) = (quantum D.1 (V b).caller).embed (target D.1 (V b).caller n) := by
  have F := T.nice b
  have N := newborn T hb
  obtain ⟨s, hs0, H⟩ := id F.disk
  unfold rimAt
  rw [T.label, fresh_label F N.fresh N.start N.circle, P468.label_coord hs0 H N.circle (F.ends.2.2 n).1]

end CriticalFK.P2137
