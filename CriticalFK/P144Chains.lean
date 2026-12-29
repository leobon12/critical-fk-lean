import CriticalFK.P144Radii
import CriticalFK.P37Defs

/-! The finite gluing-chain assertion on p. 59. A contact needs at most
three generators: a direct link, a fold, and a direct link. Only the first
clause of polarity is needed for this bound. -/

noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P144
open S07

variable {v : CornerPath}

theorem direct_refl (u : Occurrence v) : DirectLink v u u := by
  refine ⟨rfl, rfl, ?_⟩
  intro r hr
  have : r = u.val.2 := by simpa using hr
  subst r
  exact le_rfl

theorem direct_symm {u w : Occurrence v} (h : DirectLink v u w) : DirectLink v w u := by
  refine ⟨h.1.symm, h.2.1.symm, ?_⟩
  intro r hr
  rw [min_comm, max_comm] at hr
  simpa only [← h.1, ← h.2.1] using h.2.2 r hr

theorem direct_trans {u w z : Occurrence v} (h : DirectLink v u w)
    (k : DirectLink v w z) : DirectLink v u z := by
  refine ⟨h.1.trans k.1, h.2.1.trans k.2.1, ?_⟩
  intro r hr
  have hh : r ∈ uIcc u.val.2 z.val.2 := hr
  rcases (uIcc_subset_uIcc_union_uIcc (b := w.val.2)) hh with h1 | h1
  · exact h.2.2 r h1
  · simpa only [h.1, h.2.1] using k.2.2 r h1

theorem target_height (hv : CornerRegular v) {u : Occurrence v}
    (hu : IsTargetCopy v u) : occurrenceHeight u = 0 := by
  rcases hu with hu | hu
  · simp only [occurrenceHeight, hu, P142.height_zero]
  · simp only [occurrenceHeight, hu, P142.height_end hv]

theorem height_zero_target (hv : CornerRegular v) {u : Occurrence v}
    (hu : occurrenceHeight u = 0) : IsTargetCopy v u := by
  by_contra he
  have hn : u.val.2 ≠ 0 ∧ u.val.2 ≠ contourEnd v u.val.1 := not_or.mp he
  have hp := P142.height_pos hv ⟨lt_of_le_of_ne u.2.1 hn.1.symm,
    lt_of_le_of_ne u.2.2 hn.2⟩
  change 0 < occurrenceHeight u at hp
  linarith

theorem tip_height_pos (hv : CornerRegular v) {t : ℝ≥0} {u : Occurrence v}
    (hu : IsTipCopy v t u) : 0 < occurrenceHeight u := by
  have hp := P142.sidePath_pos (a := u.val.1) hv hu.1
  have hl : 0 < sideLeft v u.val.1 t := by
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
    · subst t
      simpa only [P142.sideLeft_zero] using hp
    · exact hv.2.2.2.2.1 u.val.1 t ht hu.1
  have ht := hu.1
  rcases hu.2 with hu | hu <;> simp only [occurrenceHeight, hu]
  · rw [(P142.height_tips hv ‹_›).1]
    exact hl
  · rw [(P142.height_tips hv ‹_›).2]
    exact hp

def Fold (v : CornerPath) (u w : Occurrence v) : Prop :=
  (∃ t, IsTipCopy v t u ∧ IsTipCopy v t w) ∨
    (IsTargetCopy v u ∧ IsTargetCopy v w)

theorem fold_symm {u w : Occurrence v} (h : Fold v u w) : Fold v w u := by
  rcases h with ⟨t, hu, hw⟩ | ⟨hu, hw⟩
  · exact .inl ⟨t, hw, hu⟩
  · exact .inr ⟨hw, hu⟩

theorem fold_direct_fold (hv : CornerRegular v)
    (hp : ∀ a s t, RecordLink v a s t → s = t)
    {u p q w : Occurrence v} (h1 : Fold v u p) (h2 : DirectLink v p q)
    (h3 : Fold v q w) : Fold v u w := by
  rcases h1 with ⟨s, hus, hps⟩ | ⟨hu, hpt⟩ <;>
    rcases h3 with ⟨t, hqt, hwt⟩ | ⟨hqt, hw⟩
  · have hst := hp p.val.1 s t ⟨p, q, rfl, h2.1.symm, hps, hqt, h2⟩
    subst t
    exact .inl ⟨s, hus, hwt⟩
  · have hpos := tip_height_pos hv hps
    have hz := target_height hv hqt
    exact False.elim (by linarith [h2.2.1])
  · have hpos := tip_height_pos hv hqt
    have hz := target_height hv hpt
    exact False.elim (by linarith [h2.2.1])
  · exact .inr ⟨hu, hw⟩

def ShortContact (v : CornerPath) (u w : Occurrence v) : Prop :=
  DirectLink v u w ∨ ∃ p q, DirectLink v u p ∧ Fold v p q ∧ DirectLink v q w

theorem short_symm {u w : Occurrence v} (h : ShortContact v u w) : ShortContact v w u := by
  rcases h with h | ⟨p, q, h1, h2, h3⟩
  · exact .inl (direct_symm h)
  · exact .inr ⟨q, p, direct_symm h3, fold_symm h2, direct_symm h1⟩

theorem short_trans (hv : CornerRegular v)
    (hp : ∀ a s t, RecordLink v a s t → s = t)
    {u w z : Occurrence v} (h : ShortContact v u w) (k : ShortContact v w z) :
    ShortContact v u z := by
  rcases h with h | ⟨p, q, h1, h2, h3⟩ <;>
    rcases k with k | ⟨p', q', k1, k2, k3⟩
  · exact .inl (direct_trans h k)
  · exact .inr ⟨p', q', direct_trans h k1, k2, k3⟩
  · exact .inr ⟨p, q, h1, h2, direct_trans h3 k⟩
  · exact .inr ⟨p, q', h1, fold_direct_fold hv hp h2 (direct_trans h3 k1) k2, k3⟩

theorem contact_short (hv : CornerRegular v)
    (hp : ∀ a s t, RecordLink v a s t → s = t)
    {u w : Occurrence v} (h : Contact v u w) : ShortContact v u w := by
  induction h with
  | rel u w h =>
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨u, w, direct_refl u, h, direct_refl w⟩
  | refl u => exact .inl (direct_refl u)
  | symm _ _ _ ih => exact short_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact short_trans hv hp ih1 ih2

theorem short_contact {u w : Occurrence v} (h : ShortContact v u w) : Contact v u w := by
  rcases h with h | ⟨p, q, h1, h2, h3⟩
  · exact .rel _ _ (.inl h)
  · exact .trans _ _ _ (.rel _ _ (.inl h1))
      (.trans _ _ _ (.rel _ _ (.inr h2)) (.rel _ _ (.inl h3)))

theorem contact_iff_short (hv : CornerRegular v) (hp : Polarity v)
    (u w : Occurrence v) : Contact v u w ↔ ShortContact v u w :=
  ⟨contact_short hv hp.1, short_contact⟩

theorem contact_chain_bound (hv : CornerRegular v) (hp : Polarity v)
    {u w : Occurrence v} (h : Contact v u w) :
    ∃ n ≤ 3, P37.RelationChain (ContactGenerator v) n u w := by
  rcases contact_short hv hp.1 h with h | ⟨p, q, h1, h2, h3⟩
  · exact ⟨1, by norm_num, u, rfl, .inl h⟩
  · exact ⟨3, le_rfl, q, ⟨p, ⟨u, rfl, .inl h1⟩, .inr h2⟩, .inl h3⟩

end CriticalFK.P144
