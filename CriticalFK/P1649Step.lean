import CriticalFK.P1649Slots
import CriticalFK.P1350
import CriticalFK.P964Pool
import CriticalFK.P965Defs

/-! P1649: labels on the frames of one caller, stated without the states: `On`, `IsA`, `IsT`, `Bd`, `Lies`, `Rim`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 S03 P799 P961 P965 P872

/-- `v` stands at height `g` of the side `s` at state `l`. -/
def On (x : PalmSample) (n : S12.Address) (l : ℕ) (s : F14.Side) (g v : ℕ) : Prop :=
  ∃ z, mosaicState x n l = some z ∧ (z.frame.sideList s)[g]? = some v
def IsA (x : PalmSample) (n : S12.Address) (l v : ℕ) : Prop := ∃ z, mosaicState x n l = some z ∧ z.frame.active = v
def IsT (x : PalmSample) (n : S12.Address) (l v : ℕ) : Prop := ∃ z, mosaicState x n l = some z ∧ z.frame.target = v
/-- `v` is on the boundary at state `l`. -/
def Bd (x : PalmSample) (n : S12.Address) (l v : ℕ) : Prop := ∃ z, mosaicState x n l = some z ∧ v ∈ z.disk.boundary
/-- `v` is the number of a dart of the disk of the caller. -/
def Lies (x : PalmSample) (n : S12.Address) (v : ℕ) : Prop := ∃ d ∈ P873.nameDarts x n, sideNumber d = v
/-- `v` stands at the place `p` of the rim of the caller. -/
def Rim (x : PalmSample) (n : S12.Address) (p v : ℕ) : Prop := ∃ c, mosaicCaller x n = some c ∧ c.disk.boundary[p]? = some v
def Alive (x : PalmSample) (n : S12.Address) : Prop := (∃ c, mosaicCaller x n = some c) ∧ 0 < (mosaicTrace x n).length

variable {x : PalmSample} {n : S12.Address} {l t u : ℕ} {s s' : F14.Side} {g g' v v' : ℕ}

theorem Alive.valid (H : Alive x n) {z} (hz : mosaicState x n l = some z) : z.Valid := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H; exact valid_state hc h0 hz

theorem On.len (h : On x n l s g v) : g < sideLen x n l s := by
  obtain ⟨z, hz, h⟩ := h
  rw [sideLen_eq hz]; exact (List.getElem?_eq_some_iff.1 h).1

theorem On.val (h : On x n l s g v) (h' : On x n l s g v') : v = v' := by
  obtain ⟨z, hz, h⟩ := h; obtain ⟨z', hz', h'⟩ := h'
  cases hz.symm.trans hz'; exact Option.some.inj (h.symm.trans h')

theorem frame_nodup {b : SlotFrame} (hb : b.Valid) : b.left.Nodup ∧ b.right.Nodup ∧ ∀ a ∈ b.left, a ∉ b.right := by
  have h3 := (List.nodup_cons.1 hb).2
  rw [List.nodup_append] at h3
  obtain ⟨h4, h5, h6⟩ := h3
  rw [List.nodup_append] at h4
  exact ⟨h4.1, List.nodup_reverse.1 h5, fun a ha ha' => h6 a (List.mem_append_left _ ha) a (List.mem_reverse.2 ha') rfl⟩

theorem On.uniq (H : Alive x n) (h : On x n l s g v) (h' : On x n l s' g' v) : s = s' ∧ g = g' := by
  obtain ⟨z, hz, h⟩ := h; obtain ⟨z', hz', h'⟩ := h'
  cases hz.symm.trans hz'
  obtain ⟨h1, h2, h3⟩ := frame_nodup (H.valid hz).2.1
  have key : ∀ {L : List ℕ}, L.Nodup → L[g]? = some v → L[g']? = some v → g = g' := fun {L} hL a b => by
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 a
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 b
    exact (List.Nodup.getElem_inj_iff hL).1 (a2.trans b2.symm)
  cases s <;> cases s'
  · exact ⟨rfl, key h1 h h'⟩
  · exact absurd (List.mem_of_getElem? h') (h3 _ (List.mem_of_getElem? h))
  · exact absurd (List.mem_of_getElem? h) (h3 _ (List.mem_of_getElem? h'))
  · exact ⟨rfl, key h2 h h'⟩

theorem On.not_a (H : Alive x n) (h : On x n l s g v) : ¬ IsA x n l v := by
  rintro ⟨z', hz', rfl⟩
  obtain ⟨z, hz, h⟩ := h
  cases hz.symm.trans hz'; exact active_side (H.valid hz).2.1 h rfl

theorem On.not_t (H : Alive x n) (h : On x n l s g v) : ¬ IsT x n l v := by
  rintro ⟨z', hz', rfl⟩
  obtain ⟨z, hz, h⟩ := h
  cases hz.symm.trans hz'; exact target_side (H.valid hz).2.1 h rfl

theorem IsA.not_t (H : Alive x n) (h : IsA x n l v) : ¬ IsT x n l v := by
  rintro ⟨z', hz', rfl⟩
  obtain ⟨z, hz, h⟩ := h
  cases hz.symm.trans hz'; exact target_active (H.valid hz).2.1 h.symm

theorem IsA.val (h : IsA x n l v) (h' : IsA x n l v') : v = v' := by
  obtain ⟨z, hz, rfl⟩ := h; obtain ⟨z', hz', rfl⟩ := h'; cases hz.symm.trans hz'; rfl
theorem IsT.val (h : IsT x n l v) (h' : IsT x n l v') : v = v' := by
  obtain ⟨z, hz, rfl⟩ := h; obtain ⟨z', hz', rfl⟩ := h'; cases hz.symm.trans hz'; rfl

theorem bd_iff (H : Alive x n) : Bd x n l v ↔ IsA x n l v ∨ IsT x n l v ∨ ∃ s g, On x n l s g v := by
  constructor
  · rintro ⟨z, hz, h⟩
    rcases (mem_boundary (H.valid hz)).1 h with h | h | ⟨s, g, h⟩
    · exact .inl ⟨z, hz, h.symm⟩
    · exact .inr (.inl ⟨z, hz, h.symm⟩)
    · exact .inr (.inr ⟨s, g, z, hz, h⟩)
  · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩ | ⟨s, g, z, hz, h⟩)
    · exact ⟨z, hz, (mem_boundary (H.valid hz)).2 (.inl h.symm)⟩
    · exact ⟨z, hz, (mem_boundary (H.valid hz)).2 (.inr (.inl h.symm))⟩
    · exact ⟨z, hz, (mem_boundary (H.valid hz)).2 (.inr (.inr ⟨s, g, h⟩))⟩

theorem On.bd (H : Alive x n) (h : On x n l s g v) : Bd x n l v := (bd_iff H).2 (.inr (.inr ⟨s, g, h⟩))
theorem IsA.bd (H : Alive x n) (h : IsA x n l v) : Bd x n l v := (bd_iff H).2 (.inl h)
theorem IsT.bd (H : Alive x n) (h : IsT x n l v) : Bd x n l v := (bd_iff H).2 (.inr (.inl h))

theorem on_exists (h : g < sideLen x n l s) : ∃ v, On x n l s g v := by
  unfold sideLen at h
  cases hz : mosaicState x n l with
  | none => rw [hz] at h; simp at h
  | some z =>
    rw [hz] at h
    exact ⟨_, z, hz, List.getElem?_eq_getElem h⟩

theorem state_some (H : Alive x n) (hl : l ≤ (mosaicTrace x n).length) : ∃ z, mosaicState x n l = some z := by
  obtain ⟨c, hc⟩ := H.1
  rcases Nat.eq_zero_or_pos l with rfl | hp
  · exact ⟨_, P874.requestState_zero hc⟩
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    obtain ⟨z, -, -, -, -, h⟩ := step_data hc (List.getElem?_eq_getElem (show k < (mosaicTrace x n).length by omega))
    exact ⟨_, h⟩

/-! Two states. -/

theorem On.old (H : Alive x n) (htu : t ≤ u) (ht : ∃ z, mosaicState x n t = some z) (h : On x n u s g v) :
    (Bd x n t v ↔ g < low x n t u s) ∧ (g < low x n t u s → On x n t s g v) := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  obtain ⟨z, hz⟩ := ht; obtain ⟨w, hw, h⟩ := h
  obtain ⟨h1, h2⟩ := side_old hc h0 htu hz hw h
  exact ⟨⟨fun ⟨z', hz', h'⟩ => h1.1 (by cases hz.symm.trans hz'; exact h'), fun h' => ⟨z, hz, h1.2 h'⟩⟩, fun h' => ⟨z, hz, h2 h'⟩⟩

theorem On.new (H : Alive x n) (htu : t ≤ u) (hu : ∃ z, mosaicState x n u = some z) (h : On x n t s g v) (hg : g < low x n t u s) :
    On x n u s g v := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  obtain ⟨w, hw⟩ := hu; obtain ⟨z, hz, h⟩ := h
  exact ⟨w, hw, side_new hc h0 htu hz hw h hg⟩

theorem IsA.gone (H : Alive x n) (htu : t < u) (h : IsA x n t v) : ¬ Bd x n u v := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  rintro ⟨w, hw, h'⟩
  obtain ⟨z, hz, rfl⟩ := h
  exact active_gone hc htu hz hw h'

theorem IsA.old (H : Alive x n) (htu : t < u) (h : IsA x n u v) (hv : Bd x n t v) : ∃ s, On x n t s (sideLen x n u s) v := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨z, hz, hv⟩ := hv
  obtain ⟨s, h⟩ := top_old hc h0 htu hz hw hv
  exact ⟨s, z, hz, by rw [sideLen_eq hw]; exact h⟩

theorem isT_iff (H : Alive x n) (ht : ∃ z, mosaicState x n t = some z) (hu : ∃ z, mosaicState x n u = some z) :
    IsT x n t v ↔ IsT x n u v := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  obtain ⟨z, hz⟩ := ht; obtain ⟨w, hw⟩ := hu
  have h1 := P874.requestState_zero hc
  have e1 := target_state hc h1 hz
  have e2 := target_state hc h1 hw
  constructor
  · rintro ⟨z', hz', rfl⟩; cases hz.symm.trans hz'; exact ⟨w, hw, e2.trans e1.symm⟩
  · rintro ⟨z', hz', rfl⟩; cases hw.symm.trans hz'; exact ⟨z, hz, e1.trans e2.symm⟩

/-- A label which is on the boundary at two states is there at all states between. -/
theorem Bd.mid (H : Alive x n) {i : ℕ} (h1 : t ≤ i) (h2 : i ≤ u) (h : Bd x n t v) (h' : Bd x n u v) : Bd x n i v := by
  obtain ⟨w, hw, h'⟩ := h'
  have hl := P1374.state_length (by rw [hw]; rfl)
  obtain ⟨y, hy⟩ := state_some H (h2.trans hl)
  have H' := H
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  obtain ⟨z, hz, h⟩ := h
  have ho := old_state hc h1 hz hy (oldBoundary_of_subset (H'.valid hz).1 fun _ h => h)
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 h'
  obtain ⟨d', hd'⟩ := (state_anti hc h2 hy hw).2 ⟨d, rfl⟩
  exact ⟨y, hy, P1312.mem_boundary.2 ⟨d', ho d' (by rw [hd', hd]; exact h), by rw [hd', hd]⟩⟩

/-- If the active slot is an old one then its side was never shorter. -/
theorem IsA.low (H : Alive x n) (htu : t < u) (h : IsA x n u v) (h' : On x n t s (sideLen x n u s) v) :
    low x n t u s = sideLen x n u s := by
  refine le_antisymm (low_le htu.le le_rfl s) (le_csInf ⟨_, t, le_rfl, htu.le, rfl⟩ ?_)
  rintro k ⟨i, h1, h2, rfl⟩
  rcases h2.lt_or_eq with h3 | rfl
  swap
  · exact le_rfl
  have hi := Bd.mid H h1 h2 (h'.bd H) (h.bd H)
  have hi' : ∃ z, mosaicState x n i = some z := hi.imp fun _ h => h.1
  have ht' : ∃ z, mosaicState x n t = some z := h'.imp fun _ h => h.1
  rcases (bd_iff H).1 hi with h4 | h4 | ⟨s2, g2, h4⟩
  · exact absurd (h.bd H) (h4.gone H h3)
  · exact absurd ((isT_iff H ht' hi').2 h4) (h'.not_t H)
  · obtain ⟨h5, h6⟩ := h4.old H h1 ht'
    obtain ⟨rfl, h7⟩ := h'.uniq H (h6 (h5.1 (h'.bd H)))
    rw [h7]; exact h4.len.le

/-- **What becomes of a label of a side**: it stays if it is below the least length; it is the new active slot if this one is old and it
stands at its height; otherwise it leaves the boundary. -/
theorem On.later (H : Alive x n) (htu : t < u) (hu : ∃ z, mosaicState x n u = some z) (h : On x n t s g v) :
    (Bd x n u v ↔ g < P965.low x n t u s ∨ IsA x n u v) ∧ (IsA x n u v → g = sideLen x n u s ∧ P965.low x n t u s = sideLen x n u s) := by
  have ht : ∃ z, mosaicState x n t = some z := h.imp fun _ h => h.1
  have hb := h.bd H
  refine ⟨⟨fun h' => ?_, ?_⟩, fun h' => ?_⟩
  · rcases (bd_iff H).1 h' with h2 | h2 | ⟨s2, g2, h2⟩
    · exact .inr h2
    · exact absurd ((isT_iff H ht hu).2 h2) (h.not_t H)
    · obtain ⟨h3, h4⟩ := h2.old H htu.le ht
      have h5 := h3.1 hb
      obtain ⟨rfl, rfl⟩ := h.uniq H (h4 h5)
      exact .inl h5
  · rintro (h' | h')
    · exact (h.new H htu.le hu h').bd H
    · exact h'.bd H
  · obtain ⟨s2, h2⟩ := h'.old H htu hb
    obtain ⟨rfl, rfl⟩ := h.uniq H h2
    exact ⟨rfl, h'.low H htu h2⟩

/-- Of two old labels of one side the one which leaves the boundary earlier is higher. -/
theorem On.order (H : Alive x n) (htu : t ≤ u) (hu : ∃ z, mosaicState x n u = some z) (h : On x n t s g v) (h' : On x n t s g' v')
    (hv : ¬ Bd x n u v) (hv' : Bd x n u v') : g' < g := by
  rcases htu.lt_or_eq with htu | rfl
  swap
  · exact absurd (h.bd H) hv
  obtain ⟨a1, -⟩ := h.later H htu hu
  obtain ⟨b1, b2⟩ := h'.later H htu hu
  have h1 : ¬ g < P965.low x n t u s := fun h => hv (a1.2 (.inl h))
  rcases b1.1 hv' with h2 | h2
  · omega
  · obtain ⟨h3, h4⟩ := b2 h2
    refine lt_of_le_of_ne (by omega) fun e => hv ?_
    subst e; rw [h.val h']; exact hv'

theorem Bd.lies (H : Alive x n) (h : Bd x n l v) : Lies x n v := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 h
  exact ⟨_, st_sub hc l ⟨z, hz, ⟨d, rfl⟩⟩, hd⟩

/-! The first frame, in places of the rim. -/

theorem rim_facts {c} (hc : mosaicCaller x n = some c) (hv : P656.CallerValid c) (ht : (c.target x.2.1).isSome) :
    ∃ R T S : ℕ, c.disk.boundary.length = R ∧ (T : ℤ) = targetAt x n ∧ (R : ℤ) = rimLen x n ∧ S = c.sourceIndex ∧ T < R ∧ S < R ∧
      R = sideLen x n 0 .left + sideLen x n 0 .right + 2 ∧
      (S + sideLen x n 0 .left + 1 = T ∨ S + sideLen x n 0 .left + 1 = T + R) ∧
      mosaicState x n 0 = some ⟨c.disk, frameAt c.disk.boundary S T⟩ := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  have hp := P656.target_perimeter hv (by simp [ht])
  have hS : c.sourceIndex < c.disk.filling.1 := hv.2.2.resolve_right (by omega)
  obtain ⟨h1, h2⟩ := P656.target_spec ht
  have hnd := P656.boundary_nodup c.disk hv.1
  have hlen := P656.boundary_length c.disk
  have hT : c.disk.boundary.idxOf t < c.disk.boundary.length := List.idxOf_lt_length_iff.2 (hv.2.1 t h1)
  have hne : c.disk.boundary.idxOf t ≠ c.sourceIndex := fun h => h2 (by
    have h3 := List.getElem?_idxOf (hv.2.1 t h1)
    unfold FanCaller.active
    rw [← h, h3]; rfl)
  have e1 : targetAt x n = c.disk.boundary.idxOf t := by simp [targetAt, hc, ht]
  have e0 : mosaicState x n 0 = some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ := by
    simp [mosaicState, hc, ht]
  have hs : ∀ s, sideLen x n 0 s = ((frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).sideList s).length := fun s => by
    simp only [sideLen, e0, Option.map_some, Option.getD_some]
  refine ⟨_, c.disk.boundary.idxOf t, c.sourceIndex, rfl, e1.symm, by simp [rimLen, hc], rfl, hT, by omega, ?_, ?_, e0⟩
  all_goals
    simp only [hs]
    have hg := P1350.gap_mod (p := c.disk.boundary.length) (s := c.sourceIndex) (by omega) hT
    simp only [frameAt, SlotFrame.sideList, List.length_reverse, List.length_drop, List.length_take, List.length_rotate, Nat.mod_eq_of_lt hT]
    rw [hg]
    split_ifs with h <;> omega

end CriticalFK.P1649
