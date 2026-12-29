import CriticalFK.P1996Pieces

/-! P2183, part 1 (deterministic): partner passages and partner ends of two inputs (`P598.SamePassage`, `P598.SameEnd`) show the same sets for all parts of the time interval, and their children correspond with equal perimeters and equal
cells below them (`Twins id 1`), so the callers of equal rank show the same sets. The proofs are those of `P1996.passage_partner`, `P1996.end_partner`, for one given partner. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2183
open I01 P598 P1996

variable {v v' : SurfaceInput} {W : Set ℂ}

theorem twin_of {d d' : S12.Address} (h : SameChild .marks v d v' d') : Twin id 1 v d v' d' := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, h⟩ := h
    rw [preimage_id, h e]
  · obtain ⟨p, p', h1, h2, h3⟩ := SameChild.perim h
    exact ⟨p, p', h1, h2, by rw [h3, one_mul]⟩

/-- **Partner passages** show the same sets between two inner times, and have the same children. -/
theorem passage_same {a a' : S12.Address} {s t s' : ℝ≥0} (hP : SamePassage .marks W v a s t v' a' s') (hlt : s < t) (hin : span v a s t ⊆ pt '' W) :
    (∀ u r : ℝ≥0, r ≤ t - s → span v a (s + u) (s + r) = span v' a' (s' + u) (s' + r)) ∧ Twins id 1 v (kidsIn v (a,s,t)) v' (kidsIn v' (a',s',s' + (t - s))) := by
  obtain ⟨q, q', e1, e2, -, -, -, e6, -, e8, -⟩ := hP
  have hst : s + (t - s) = t := add_tsub_cancel_of_le hlt.le
  have k1 (u : ℝ≥0) (k : Fin 2) (i : ℕ) (hu : 0 < u) (hu' : u < t - s) (hb : BornAt v a i k (s + u)) :
      ∃ i', BornAt v' a' i' k (s' + u) ∧ SameChild .marks v (kid a i) v' (kid a' i') := by
    obtain ⟨i', g1, g2⟩ := (e8 u k hu hu'.le).1 i hb
    exact ⟨i', g1, g2.2.1 ((kid_span hb (lt_add_of_pos_right s hu) (hst ▸ add_lt_add_right hu' s)).trans hin)⟩
  have k2 (u : ℝ≥0) (k : Fin 2) (i' : ℕ) (hu : 0 < u) (hu' : u < t - s) (hb : BornAt v' a' i' k (s' + u)) :
      ∃ i, BornAt v a i k (s + u) ∧ SameChild .marks v (kid a i) v' (kid a' i') := by
    obtain ⟨i, g1, g2⟩ := (e8 u k hu hu'.le).2 i' hb
    exact ⟨i, g1, g2.2.1 ((kid_span g1 (lt_add_of_pos_right s hu) (hst ▸ add_lt_add_right hu' s)).trans hin)⟩
  have dec {s τ r : ℝ≥0} (h1 : s < τ) (h2 : τ < s + r) : ∃ u, 0 < u ∧ u < r ∧ τ = s + u :=
    ⟨τ - s, tsub_pos_of_lt h1, by rwa [← add_lt_add_iff_left s, add_tsub_cancel_of_le h1.le], (add_tsub_cancel_of_le h1.le).symm⟩
  refine ⟨fun u r hr => ?_, ?_, ?_⟩
  · unfold span
    congr 1
    refine Subset.antisymm (iUnion₂_subset ?_) (iUnion₂_subset ?_)
    · rintro i ⟨k, τ, g1, g2, g3⟩
      obtain ⟨y, y1, y2, rfl⟩ := dec ((le_self_add).trans_lt g2) g3
      obtain ⟨i', g4, g5⟩ := k1 y k i y1 (y2.trans_le hr) g1
      rw [SameChild.core_eq g5]
      exact subset_iUnion₂_of_subset i' ⟨k, _, g4, add_lt_add_right ((add_lt_add_iff_left s).1 g2) s', add_lt_add_right y2 s'⟩ subset_rfl
    · rintro i ⟨k, τ, g1, g2, g3⟩
      obtain ⟨y, y1, y2, rfl⟩ := dec ((le_self_add).trans_lt g2) g3
      obtain ⟨i', g4, g5⟩ := k2 y k i y1 (y2.trans_le hr) g1
      rw [← SameChild.core_eq g5]
      exact subset_iUnion₂_of_subset i' ⟨k, _, g4, add_lt_add_right ((add_lt_add_iff_left s').1 g2) s, add_lt_add_right y2 s⟩ subset_rfl
  · rintro _ ⟨i, k, τ, rfl, g1, g2, g3⟩
    obtain ⟨y, y1, y2, rfl⟩ := dec g2 (show τ < s + (t - s) from hst.symm ▸ g3)
    obtain ⟨i', g4, g5⟩ := k1 y k i y1 y2 g1
    exact ⟨_, ⟨i', k, _, rfl, g4, lt_add_of_pos_right s' y1, add_lt_add_right y2 s'⟩, twin_of g5⟩
  · rintro _ ⟨i, k, τ, rfl, g1, g2, g3⟩
    obtain ⟨y, y1, y2, rfl⟩ := dec g2 g3
    obtain ⟨i', g4, g5⟩ := k2 y k i y1 y2 g1
    exact ⟨_, ⟨i', k, _, rfl, g4, lt_add_of_pos_right s y1, hst ▸ add_lt_add_right y2 s⟩, twin_of g5⟩

/-- The same at rational fractions of the two durations. -/
theorem passage_cut {a a' : S12.Address} {s t s' : ℝ≥0} (hP : SamePassage .marks W v a s t v' a' s') (hlt : s < t) (hin : span v a s t ⊆ pt '' W) (u w : ℚ) :
    span v a (cutTime s t u) (cutTime s t (min w 1)) = span v' a' (cutTime s' (s' + (t - s)) u) (cutTime s' (s' + (t - s)) (min w 1)) := by
  unfold cutTime
  rw [add_tsub_cancel_left]
  refine (passage_same hP hlt hin).1 _ _ (mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 ?_))
  exact_mod_cast min_le_right w 1

/-- **Partner ends** have the same children. -/
theorem end_same {a a' : S12.Address} {s s' : ℝ≥0} (hE : SameEnd .marks v a s v' a' s') (t t' : ℝ≥0) : Twins id 1 v (kidsAfter v (a,s,t)) v' (kidsAfter v' (a',s',t')) := by
  obtain ⟨q, q', e1, e2, -, -, -, -, -, -, -, e10⟩ := hE
  have dec {s τ : ℝ≥0} (h1 : s < τ) : ∃ u, 0 < u ∧ τ = s + u := ⟨τ - s, tsub_pos_of_lt h1, (add_tsub_cancel_of_le h1.le).symm⟩
  constructor
  · rintro _ ⟨i, k, τ, rfl, g1, g2⟩
    obtain ⟨y, y1, rfl⟩ := dec g2
    obtain ⟨i', g4, g5⟩ := (e10 y k y1).1 i g1
    exact ⟨_, ⟨i', k, _, rfl, g4, lt_add_of_pos_right s' y1⟩, twin_of g5⟩
  · rintro _ ⟨i, k, τ, rfl, g1, g2⟩
    obtain ⟨y, y1, rfl⟩ := dec g2
    obtain ⟨i', g4, g5⟩ := (e10 y k y1).2 i g1
    exact ⟨_, ⟨i', k, _, rfl, g4, lt_add_of_pos_right s y1⟩, twin_of g5⟩

theorem end_rest {a a' : S12.Address} {s s' : ℝ≥0} (hE : SameEnd .marks v a s v' a' s') : P598.rest .marks v a s = P598.rest .marks v' a' s' := by
  obtain ⟨q, q', -, -, -, -, -, -, -, -, e, -⟩ := hE; exact e

end CriticalFK.P2183
