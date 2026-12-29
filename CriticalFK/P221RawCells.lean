import CriticalFK.P221RawWallStates
import CriticalFK.P215ParentCells

/-! Full-cell recognition after arbitrary raw continuations. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem raw_step_index (R : HalfNode) (a : List ℕ) (i : ℕ)
    (h : (points (sweepNode R.domain R.mean R.field (a ++ [i])).domain).Nonempty) :
    CellIndex (sweepNode R.domain R.mean R.field a).domain
      (P211.HL (sweepNode R.domain R.mean R.field a)) i := by
  obtain ⟨z, hz⟩ := h
  rw [P214.sweepNode_append_singleton] at hz
  exact P202.index_of_mem hz

theorem raw_node_field (R : HalfNode) (T : PlaneField)
    (hf : R.field = restrictField R.domain T) (a : List ℕ) :
    (sweepNode R.domain R.mean R.field a).field =
      restrictField (sweepNode R.domain R.mean R.field a).domain T := by
  rw [P211.field_restrict]
  exact (congrArg (restrictField (sweepNode R.domain R.mean R.field a).domain) hf).trans
    (Lib.N21_2.restrictField_trans
      (P214.sweepNode_domain_subset_root R.domain R.mean R.field a) le_top _)

section
variable {J : AuxiliaryField} (C : P211.Ctx J)
  {p : Bool} {W : S10.Wall} (hW : Occurs (walls p J) W)
  (R : HalfNode) (τ : ℝ) (hS : RawEvenWallState J R τ)
  (hR : RawNice R) (hb : Bornology.IsBounded (points R.domain))
  (hf : R.field = restrictField R.domain (liftAtWall J W))
include C hW hS hR hb hf

theorem raw_even_fullCells (hF : P215.FullCells (walls false J) R) (n : ℕ) :
    ∀ a : List ℕ, a.length = 2 * n →
      (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
        P215.FullCells (walls false J) (sweepNode R.domain R.mean R.field a) := by
  induction n with
  | zero =>
    intro a ha _
    obtain rfl := List.length_eq_zero_iff.mp ha
    exact hF
  | succ n ih =>
    intro a ha hne
    rcases List.eq_nil_or_concat a with rfl | ⟨e, i, rfl⟩
    · simp at ha
    rcases List.eq_nil_or_concat e with rfl | ⟨b, j, rfl⟩
    · simp at ha; omega
    simp only [List.concat_eq_append] at ha hne ⊢
    have hlen : b.length = 2 * n := by simp at ha; omega
    have hne1 := hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field (b ++ [j]) [i])
    have hne0 := hne1.mono (P214.sweepNode_domain_subset R.domain R.mean R.field b [j])
    have hj := raw_step_index R b j hne1
    have hi := raw_step_index R (b ++ [j]) i hne
    have hn := hR b hne0
    have hm := hR (b ++ [j] ++ [i]) hne
    have hst := raw_even_wall_states C hW R τ hS hR hb hf n b hlen hne0
    have hfield := raw_node_field R (liftAtWall J W) hf (b ++ [j] ++ [i])
    rw [P214.sweepNode_append_singleton] at hi
    rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at hm hfield ⊢
    by_cases he : (P211.ch (P211.ch (sweepNode R.domain R.mean R.field b) j) i).mean =
        (sweepNode R.domain R.mean R.field b).mean
    · have hu := P211.under_step (P211.under_refl _) hn hj hi he
      exact P215.fullCells_under (C.val false) (ih b hlen hne0)
        ⟨hu.sub, hu.up, hu.down⟩
        ((P202.cell_le' _ _ _).trans (P202.cell_le' _ _ _)) hm.two
        (hb.subset (P214.sweepNode_domain_subset_root _ _ _ b))
    · obtain ⟨k, hk, hek⟩ := P211.term_cell hn.comp hn.kids hj hi he
      apply P215.fullCells_island C hW hm hfield
        (hb.subset ((P202.cell_le' _ _ _).trans ((P202.cell_le' _ _ _).trans
          (P214.sweepNode_domain_subset_root R.domain R.mean R.field b))))
      change P211.EW _ (P211.ch (P211.ch _ j) i).domain
      rw [hek]
      exact hst.ordinary k hk

theorem raw_odd_fullCells
    (hF : ∀ i, CellIndex R.domain (P211.HL R) i →
      P215.FullCells (walls true J) (P211.ch R i)) (n : ℕ) :
    ∀ a : List ℕ, a.length = 2 * n + 1 →
      (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
        P215.FullCells (walls true J) (sweepNode R.domain R.mean R.field a) := by
  induction n with
  | zero =>
    intro a ha hne
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (by omega : a.length = 1)
    exact hF i (raw_step_index R [] i hne)
  | succ n ih =>
    intro a ha hne
    rcases List.eq_nil_or_concat a with rfl | ⟨e, k, rfl⟩
    · simp at ha
    rcases List.eq_nil_or_concat e with rfl | ⟨d, i, rfl⟩
    · simp at ha
    simp only [List.concat_eq_append] at ha hne ⊢
    have hd : d.length = 2 * n + 1 := by simp at ha; omega
    have he : (d ++ [i]).length = 2 * (n + 1) := by simp [hd]; omega
    have hne1 := hne.mono (P214.sweepNode_domain_subset R.domain R.mean R.field (d ++ [i]) [k])
    have hne0 := hne1.mono (P214.sweepNode_domain_subset R.domain R.mean R.field d [i])
    have hi := raw_step_index R d i hne1
    have hk := raw_step_index R (d ++ [i]) k hne
    have hnd := hR d hne0
    have hne' := hR (d ++ [i]) hne1
    have hna := hR (d ++ [i] ++ [k]) hne
    have hst := raw_even_wall_states C hW R τ hS hR hb hf (n + 1) (d ++ [i]) he hne1
    have hsg : rawSign R τ (d ++ [i]) =
        (sweepNode R.domain R.mean R.field d).mean -
          (sweepNode R.domain R.mean R.field (d ++ [i])).mean := by
      simp only [rawSign, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
        ↓reduceIte, List.dropLast_concat]
    have hfield := raw_node_field R (liftAtWall J W) hf (d ++ [i] ++ [k])
    rw [P214.sweepNode_append_singleton] at hna hfield ⊢
    by_cases hm : (P211.ch (sweepNode R.domain R.mean R.field (d ++ [i])) k).mean =
        (sweepNode R.domain R.mean R.field d).mean
    · rw [P214.sweepNode_append_singleton] at hk hm hna ⊢
      have hu := P211.under_step (P211.under_refl _) hnd hi hk hm
      exact P215.fullCells_under (C.val true) (ih d hd hne0)
        ⟨hu.sub, hu.up, hu.down⟩
        ((P202.cell_le' _ _ _).trans (P202.cell_le' _ _ _)) hna.two
        (hb.subset (P214.sweepNode_domain_subset_root _ _ _ d))
    · have hlow : (P211.ch (sweepNode R.domain R.mean R.field (d ++ [i])) k).mean =
          (sweepNode R.domain R.mean R.field (d ++ [i])).mean - rawSign R τ (d ++ [i]) := by
        have hsign := hst.sign
        have hc := P211.ch_mean hne'.two hk
        rw [hsg] at hsign ⊢
        rcases hsign with hsign | hsign <;> rcases hc with hc | hc <;>
          first | linarith | (exfalso; apply hm; linarith)
      exact P215.fullCells_island C hW hna hfield
        (hb.subset ((P202.cell_le' _ _ _).trans
          (P214.sweepNode_domain_subset_root R.domain R.mean R.field (d ++ [i]))))
        ((hst.other k hk).1 hlow)

end
end CriticalFK.P221
