import CriticalFK.P656Slots
import CriticalFK.P656Callers

/-! P656: initialize the occurrence frame at distinct source and target slots. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48

theorem split_list (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    l.take i ++ [l[i]] ++ l.drop (i+1) = l := by
  have he : l.take (i+1) = l.take i ++ [l[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    rfl
  rw [← he]
  exact List.take_append_drop _ _

theorem frameAt_reverse (l : List ℕ) {s t : ℕ} (hs : s < l.length)
    (ht : t < l.length) (hst : s ≠ t) :
    (frameAt l s t).slots.reverse = l.rotate (t+1) := by
  let xs := l.rotate t
  let v := (s+l.length-t) % l.length
  have hp : 0 < l.length := by omega
  have hv : v < xs.length := by simpa [xs, v] using Nat.mod_lt (s+l.length-t) hp
  have hv0 : 0 < v := by
    have he : (v+t) % l.length = s := by
      dsimp [v]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    by_contra h
    have hz : v = 0 := by omega
    rw [hz, Nat.zero_add, Nat.mod_eq_of_lt ht] at he
    exact hst he.symm
  have hframe : frameAt l s t =
      ⟨xs[0]?.getD 0, xs[v]?.getD 0, (xs.drop (v+1)).reverse, (xs.take v).drop 1⟩ := by
    simp only [frameAt, Nat.mod_eq_of_lt ht]; rfl
  have hsplit := congrArg (List.drop 1) (split_list xs hv)
  have hle : 1 ≤ (xs.take v).length := by simp only [List.length_take]; omega
  have hr : (xs.take v).drop 1 ++ [xs[v]] ++ xs.drop (v+1) = xs.drop 1 := by
    simpa only [List.drop_append, List.length_append, List.length_singleton,
      Nat.sub_eq_zero_of_le hle, List.drop_zero,
      Nat.sub_eq_zero_of_le (show 1 ≤ (xs.take v).length+1 by omega)] using hsplit
  rw [hframe, slots_reverse]
  simp only [List.reverse_reverse, List.getElem?_eq_getElem hv, Option.getD_some]
  rw [hr]
  have hx : 0 < xs.length := by simp only [xs, List.length_rotate]; omega
  have he : xs.take 1 = [xs[0]?.getD 0] := by
    simpa [List.getElem?_eq_getElem hx] using (List.take_add_one (l := xs) (i := 0))
  rw [← he, ← List.rotate_eq_drop_append_take (by omega)]
  exact List.rotate_rotate _ _ _

theorem frameAt_valid (l : List ℕ) (hl : l.Nodup) {s t : ℕ}
    (hs : s < l.length) (ht : t < l.length) (hst : s ≠ t) :
    (frameAt l s t).Valid := by
  unfold SlotFrame.Valid
  rw [← List.nodup_reverse, frameAt_reverse l hs ht hst]
  simpa using hl

theorem caller_initial {k : ℕ} {x : FiniteSample k}
    {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {t : ℕ}
    (ht : c.target x = some t) :
    (PeelState.mk c.disk (frameAt c.disk.boundary c.sourceIndex
      (c.disk.boundary.idxOf t))).Valid := by
  have hspec := target_spec ht
  have htm := hc.2.1 t hspec.1
  have hp := target_perimeter hc (by simp [ht])
  have hs : c.sourceIndex < c.disk.boundary.length := by
    rw [boundary_length]
    exact hc.2.2.resolve_right (by omega)
  have htt : c.disk.boundary.idxOf t < c.disk.boundary.length :=
    List.idxOf_lt_length_iff.mpr htm
  have hne : c.sourceIndex ≠ c.disk.boundary.idxOf t := by
    intro he
    apply hspec.2
    simp only [FanCaller.active, he, List.getElem?_idxOf htm, Option.getD_some]
  exact ⟨hc.1, frameAt_valid _ (boundary_nodup _ hc.1) hs htt hne,
    _, frameAt_reverse _ hs htt hne⟩

theorem caller_initial_root {k : ℕ} {x : FiniteSample k}
    {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {t : ℕ}
    (ht : c.target x = some t) {E : Filling} {r}
    (hr : IsReroot E c.disk.filling c.sourceIndex r) :
    Rooted ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ E r := by
  have hp := target_perimeter hc (by simp [ht])
  have hs : c.sourceIndex < c.disk.boundary.length := by
    rw [boundary_length]; exact hc.2.2.resolve_right (by omega)
  refine ⟨⟨_, hr⟩, ?_⟩
  rw [atRoot_boundary _ hr, List.getElem?_rotate (by omega), Nat.zero_add,
    Nat.mod_eq_of_lt hs, frameAt_active _ hs]
  rw [List.getElem?_eq_getElem hs]
  rfl

end CriticalFK.P656
