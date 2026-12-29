import CriticalFK.P73SplitFaceCycles
import CriticalFK.P73TriangleCounts

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {s : ℕ} (D : Disk s) (k : ℕ) (hk : 0 < k) (hle : k ≤ s + 1)
include hk hle

theorem chord_root_union (x : ChordDart D) :
    (capFace D).SameCycle (.inr ()) (pointRetr ((capFace D)^[k] (.inr ())) x) ↔
      (chordFace D k).SameCycle (.inr ()) x ∨
        (chordFace D k).SameCycle (.inl (.inr ())) x := by
  rw [chordFace_eq]
  exact splitFace_root_union _ _ _ hk
    (by rw [← cycleSize_eq_period, capFace_root_size]; exact hle) x

theorem chord_boundary_uncrossed (x : ChordDart D)
    (hx : (chordFace D k).SameCycle (.inr ()) x ∨
      (chordFace D k).SameCycle (.inl (.inr ())) x) : ¬ chordCrossed D x := by
  have h := (chord_root_union D k hk hle x).mpr hx
  rcases x with x | u
  · exact fun hp => crossed_not_root _ _ _ x (capFace_root_crossed D) hp h
  · exact id

theorem chord_tri (x : ChordDart D)
    (hx : ¬ (chordFace D k).SameCycle (.inr ()) x)
    (hr : ¬ (chordFace D k).SameCycle (.inl (.inr ())) x) :
    P84.Tri (chordFace D k) (chordCrossed D) x := by
  rcases x with x | ⟨⟩
  · have hn : ¬ (capFace D).SameCycle (.inr ()) x := by
      intro h
      rcases (chord_root_union D k hk hle (.inl x)).mp h with h | h
      · exact hx h
      · exact hr h
    have hc := splitFace_other_counts (capFace D) (.inr ()) k hk
      (by rw [← cycleSize_eq_period, capFace_root_size]; exact hle) x hn (capCrossed D)
    rw [← chordFace_eq D k] at hc
    have ho := capFace_other D x hn
    exact tri_of_counts _ _ _ (hc.1.trans ho.1) (hc.2.trans ho.2)
  · exact (hx Perm.SameCycle.rfl).elim

theorem chord_coloring : ∃ c : ChordDart D → Bool,
    P84.Col (chordFlip D) (chordFace D k) (chordCrossed D) c ∧
      ∀ x, ((chordFace D k).SameCycle (.inr ()) x ∨
        (chordFace D k).SameCycle (.inl (.inr ())) x) → c x = true := by
  obtain ⟨c, hv, hc, hb⟩ := cap_coloring D
  let c' : ChordDart D → Bool := Sum.elim c (fun _ => true)
  have hat : c ((capFace D)^[k] (.inr ())) = true :=
    hb _ ((permGraph_reachable_iff _ _ _).mp (permGraph_iterate _ _ k))
  have hrot : ∀ x, c' (chordRotation D k x) = c' x := by
    rintro (x | ⟨⟩)
    · by_cases hx : x = (capFace D)^[k] (.inr ())
      · subst x
        change c' (pointInsert _ _ (.inl _)) = _
        rw [pointInsert_at]
        exact hat.symm
      · change c' (pointInsert _ _ (.inl x)) = _
        rw [pointInsert_other _ _ _ hx]
        exact hv x
    · change c' (pointInsert _ _ (.inr ())) = _
      rw [pointInsert_new]
      exact (hv _).trans hat
  refine ⟨c', ⟨?_, ?_⟩, ?_⟩
  · intro x
    have h := hrot (chordFace D k x)
    change c' (chordRotation D k ((chordRotation D k).symm (chordFlip D x))) = _ at h
    simpa only [Equiv.apply_symm_apply] using h
  · rintro ((x | ⟨⟩) | ⟨⟩)
    · rw [chordFlip_old]
      exact hc (.inl x)
    · rw [chordFlip_root]
      change False ↔ c (.inr ()) ≠ true
      rw [hb _ Perm.SameCycle.rfl]
      simp
    · rw [chordFlip_new]
      change False ↔ true ≠ c (.inr ())
      rw [hb _ Perm.SameCycle.rfl]
      simp
  · rintro (x | ⟨⟩) hx
    · exact hb x ((chord_root_union D k hk hle (.inl x)).mpr hx)
    · rfl

theorem chord_loops : P84.lps (chordFlip D) (chordFace D k) (chordCrossed D) = diskLoops D := by
  rw [← cap_loops D]
  unfold P84.lps
  apply Nat.card_congr
  apply Equiv.symm
  apply Quot.congr (capCrossedEquiv (capCrossed D))
  intro x y
  have hx := crossed_not_root _ _ _ x.val (capFace_root_crossed D) x.property
  change ((capFace D).SameCycle x.val y.val ∨ capFlip D x.val = y.val) ↔
    ((chordFace D k).SameCycle (.inl x.val) (.inl y.val) ∨ chordFlip D (.inl x.val) = .inl y.val)
  rw [chordFace_eq, splitFace_other_cycle _ _ _ hk
    (by rw [← cycleSize_eq_period, capFace_root_size]; exact hle) _ hx]
  congr 1
  rcases x with ⟨x | u, h⟩
  · rw [chordFlip_old, Sum.inl.injEq]
    rfl
  · exact h.elim

#print axioms chord_tri
#print axioms chord_coloring
#print axioms chord_loops
end CriticalFK.P73
