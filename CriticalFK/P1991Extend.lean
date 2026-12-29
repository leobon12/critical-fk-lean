import Mathlib

/-! P1991: **an order isomorphism between dense sets of times extends to the half-line** (`extend`). -/
noncomputable section
open Set
open scoped NNReal Classical
namespace CriticalFK.P1991

/-- P is the graph of an increasing bijection between dense subsets of [0,a) and [0,b): it lies on an increasing bijection of the half-line which takes [0,a) to [0,b). -/
theorem extend {a b : ℝ≥0} {P : Set (ℝ≥0 × ℝ≥0)} (mono : ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 ↔ p.2 < q.2) (rng : ∀ p ∈ P, p.1 < a ∧ p.2 < b)
    (d1 : ∀ s t, s < t → t < a → ∃ p ∈ P, p.1 ∈ Ioo s t) (d2 : ∀ s t, s < t → t < b → ∃ p ∈ P, p.2 ∈ Ioo s t) :
    ∃ Θ : ℝ≥0 ≃o ℝ≥0, (∀ u, Θ u < b ↔ u < a) ∧ ∀ p ∈ P, Θ p.1 = p.2 := by
  let S : ℝ≥0 → Set ℝ≥0 := fun u => {y | ∃ p ∈ P, p.1 ≤ u ∧ p.2 = y}
  let F : ℝ≥0 → ℝ≥0 := fun u => if u < a then sSup (S u) else b + (u - a)
  have bdd : ∀ u, BddAbove (S u) := fun u => ⟨b, by rintro _ ⟨p, hp, -, rfl⟩; exact (rng p hp).2.le⟩
  have Fl : ∀ {u}, u < a → F u = sSup (S u) := fun h => ite_eq_left h
  have Fr : ∀ {u}, ¬ u < a → F u = b + (u - a) := fun h => ite_eq_right h
  have low : ∀ {u} {q : ℝ≥0 × ℝ≥0}, u < a → q ∈ P → u < q.1 → F u ≤ q.2 := fun {u q} hu hq h => by
    rw [Fl hu]
    refine csSup_le' ?_
    rintro _ ⟨p, hp, h1, rfl⟩
    exact ((mono p hp q hq).1 (h1.trans_lt h)).le
  have high : ∀ {u} {q : ℝ≥0 × ℝ≥0}, u < a → q ∈ P → q.1 ≤ u → q.2 ≤ F u := fun {u q} hu hq h => by
    rw [Fl hu]; exact le_csSup (bdd u) ⟨q, hq, h, rfl⟩
  have below : ∀ {u}, u < a → F u < b := fun {u} hu => by
    obtain ⟨t, t1, t2⟩ := exists_between hu
    obtain ⟨p, hp, h1, -⟩ := d1 u t t1 t2
    exact (low hu hp h1).trans_lt (rng p hp).2
  have sm : StrictMono F := fun u v huv => by
    by_cases hv : v < a
    · have hu := huv.trans hv
      obtain ⟨p, hp, p1, p2⟩ := d1 u v huv hv
      obtain ⟨q, hq, q1, q2⟩ := d1 p.1 v p2 hv
      exact (low hu hp p1).trans_lt (((mono p hp q hq).1 q1).trans_le (high hv hq q2.le))
    · by_cases hu : u < a
      · rw [Fr hv]; exact (below hu).trans_le le_self_add
      · rw [Fr hv, Fr hu]
        exact add_lt_add_right (tsub_lt_tsub_right_of_le (not_lt.1 hu) huv) b
  have on : Function.Surjective F := fun y => by
    by_cases hy : y < b
    · let R : Set ℝ≥0 := {x | ∃ p ∈ P, p.2 ≤ y ∧ p.1 = x}
      set u := sSup R with hu
      have up : ∀ {q : ℝ≥0 × ℝ≥0}, q ∈ P → y < q.2 → u ≤ q.1 := fun {q} hq h => by
        refine csSup_le' ?_
        rintro _ ⟨p, hp, h1, rfl⟩
        exact ((mono p hp q hq).2 (h1.trans_lt h)).le
      have bR : BddAbove R := ⟨a, by rintro _ ⟨p, hp, -, rfl⟩; exact (rng p hp).1.le⟩
      have hua : u < a := by
        obtain ⟨t, t1, t2⟩ := exists_between hy
        obtain ⟨p, hp, h1, -⟩ := d2 y t t1 t2
        exact (up hp h1).trans_lt (rng p hp).1
      refine ⟨u, le_antisymm ?_ (not_lt.1 fun k => ?_)⟩
      · rw [Fl hua]
        refine csSup_le' ?_
        rintro _ ⟨p, hp, h1, rfl⟩
        by_contra k
        obtain ⟨q, hq, q1, q2⟩ := d2 y p.2 (not_le.1 k) (rng p hp).2
        exact absurd h1 (not_le.2 ((up hq q1).trans_lt ((mono q hq p hp).2 q2)))
      · obtain ⟨q, hq, q1, q2⟩ := d2 (F u) y k hy
        exact absurd (high hua hq (le_csSup bR ⟨q, hq, q2.le, rfl⟩)) (not_le.2 q1)
    · refine ⟨a + (y - b), ?_⟩
      rw [Fr (not_lt.2 le_self_add), add_tsub_cancel_left, add_tsub_cancel_of_le (not_lt.1 hy)]
  refine ⟨sm.orderIsoOfSurjective F on, fun u => ?_, fun p hp => ?_⟩
  · show F u < b ↔ u < a
    refine ⟨fun h => ?_, below⟩
    by_contra k
    rw [Fr k] at h
    exact absurd h (not_lt.2 le_self_add)
  · show F p.1 = p.2
    refine le_antisymm ?_ (high (rng p hp).1 hp le_rfl)
    rw [Fl (rng p hp).1]
    refine csSup_le' ?_
    rintro _ ⟨q, hq, h1, rfl⟩
    exact not_lt.1 fun k => absurd ((mono p hp q hq).2 k) (not_lt.2 h1)

end CriticalFK.P1991
#print axioms CriticalFK.P1991.extend
