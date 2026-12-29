import CriticalFK.P656Initial

/-! P961: side positions of the first frame, in numbers instead of dart labels. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P961
open I01 S08

theorem frameAt_map (φ : ℕ → ℕ) (l : List ℕ) (s t : ℕ) (a : F14.Side) :
    (frameAt (l.map φ) s t).sideList a = ((frameAt l s t).sideList a).map φ := by
  cases a <;>
    simp only [frameAt, SlotFrame.sideList, List.length_map, ← List.map_rotate,
      ← List.map_drop, ← List.map_take, List.map_reverse]

theorem frameAt_mem {l : List ℕ} {s t : ℕ} {a : F14.Side} {v : ℕ}
    (h : v ∈ (frameAt l s t).sideList a) : v ∈ l := by
  cases a with
  | left => exact List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_reverse.mp h))
  | right => exact List.mem_rotate.mp (List.mem_of_mem_take (List.mem_of_mem_drop h))

/-- A slot of the rim stands at a side position exactly if its number does. -/
theorem side_position {l : List ℕ} (hl : l.Nodup) {p v : ℕ} (hp : l[p]? = some v)
    (s t : ℕ) (a : F14.Side) (h : ℕ) :
    ((frameAt l s t).sideList a)[h]? = some v ↔
      ((frameAt (List.range l.length) s t).sideList a)[h]? = some p := by
  let φ : ℕ → ℕ := fun i => l[i]?.getD 0
  have hφ : (List.range l.length).map φ = l := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [φ, h2]
  obtain ⟨hpl, hpv⟩ := List.getElem?_eq_some_iff.mp hp
  have hside := frameAt_map φ (List.range l.length) s t a
  rw [hφ] at hside
  rw [hside, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨q, hq, hqv⟩
    have hql : q < l.length :=
      List.mem_range.mp (frameAt_mem (List.mem_of_getElem? hq))
    have he : l[q] = l[p] := by
      rw [hpv, ← hqv]
      simp [φ, hql]
    rwa [← hl.getElem_inj_iff.mp he]
  · intro hq
    exact ⟨p, hq, by simp [φ, hp]⟩

/-- Source and left length determine the target. -/
theorem target_index {l : List ℕ} {s t : ℕ} (hs : s < l.length) (ht : t < l.length)
    (hst : s ≠ t) : (s + (frameAt l s t).lengths.left + 1) % l.length = t := by
  have hlen : (frameAt l s t).lengths.left =
      l.length - ((s + l.length - t) % l.length + 1) := by
    simp only [frameAt, SlotFrame.lengths, List.length_reverse, List.length_drop,
      List.length_rotate, Nat.mod_eq_of_lt ht]
  rw [hlen]
  rcases lt_or_gt_of_ne hst with h | h
  · rw [Nat.mod_eq_of_lt (show s + l.length - t < l.length by omega),
      show s + (l.length - (s + l.length - t + 1)) + 1 = t by omega, Nat.mod_eq_of_lt ht]
  · rw [show s + l.length - t = (s - t) + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show s - t < l.length by omega),
      show s + (l.length - (s - t + 1)) + 1 = t + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ht]

end CriticalFK.P961

#print axioms CriticalFK.P961.side_position
#print axioms CriticalFK.P961.target_index
