import CriticalFK.P1193Defs
import CriticalFK.P1589Rel
import CriticalFK.P1230Slots

/-! P1589: `P1193.childSpot` is right: it gives the slot of the detached disk at which an old slot is found, and `none`
exactly if the old slot belongs to no dart of the detached disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S08 S48 P490 P656 P657 P799 P1193

theorem spot_eq (l r s : ℕ) : P1193.spot ⟨l, r⟩ s = if 0 < s ∧ s ≤ l then some (.left, l - s)
    else if l + 2 ≤ s ∧ s < l + r + 2 then some (.right, s - (l + 2)) else none := rfl

section frame
variable {L : List ℕ} {a : ℕ} (ha : 0 < a) (hL : a < L.length)
include ha hL

theorem frame_left (h : ℕ) (hh : h < a - 1) : ((frameAt L 0 a).sideList .left)[h]? = L[a - 1 - h]? := by
  have h1 : a % L.length = a := Nat.mod_eq_of_lt hL
  have h2 : (0 + L.length - a) % L.length = L.length - a := by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt hL) ha)
  change (((L.rotate (a % L.length)).drop ((0 + L.length - a % L.length) % L.length + 1)).reverse)[h]? = _
  rw [h1, h2, List.rotate_eq_drop_append_take hL.le, List.getElem?_reverse (by simp; omega), List.getElem?_drop,
    List.getElem?_append_right (by simp; omega), List.getElem?_take_of_lt (by simp; omega)]
  congr 1
  simp
  omega

theorem frame_right (h : ℕ) (hh : h < L.length - a - 1) : ((frameAt L 0 a).sideList .right)[h]? = L[a + 1 + h]? := by
  have h1 : a % L.length = a := Nat.mod_eq_of_lt hL
  have h2 : (0 + L.length - a) % L.length = L.length - a := by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt hL) ha)
  change (((L.rotate (a % L.length)).take ((0 + L.length - a % L.length) % L.length)).drop 1)[h]? = _
  rw [h1, h2, List.rotate_eq_drop_append_take hL.le, List.getElem?_drop, List.getElem?_take_of_lt (by omega),
    List.getElem?_append_left (by simp; omega), List.getElem?_drop]
  congr 1
  omega

theorem frame_lengths : (frameAt L 0 a).lengths = ⟨a - 1, L.length - a - 1⟩ := by
  have h1 : a % L.length = a := Nat.mod_eq_of_lt hL
  have h2 : (0 + L.length - a) % L.length = L.length - a := by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt hL) ha)
  change (⟨(((L.rotate (a % L.length)).drop ((0 + L.length - a % L.length) % L.length + 1)).reverse).length,
    (((L.rotate (a % L.length)).take ((0 + L.length - a % L.length) % L.length)).drop 1).length⟩ : SideLengths) = _
  rw [h1, h2]
  simp only [List.length_reverse, List.length_drop, List.length_take, List.length_rotate, SideLengths.mk.injEq]
  omega

theorem frame_target : (frameAt L 0 a).target = L[a] := by
  have h1 : a % L.length = a := Nat.mod_eq_of_lt hL
  change ((L.rotate (a % L.length))[0]?).getD 0 = _
  rw [h1, List.getElem?_rotate (by omega), Nat.zero_add, h1, List.getElem?_eq_getElem hL]
  rfl

theorem frame_active : (frameAt L 0 a).active = L[0]'(by omega) := by
  have h1 : a % L.length = a := Nat.mod_eq_of_lt hL
  have h2 : (0 + L.length - a) % L.length = L.length - a := by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt hL) ha)
  change ((L.rotate (a % L.length))[(0 + L.length - a % L.length) % L.length]?).getD 0 = _
  rw [h1, h2, List.getElem?_rotate (by omega), Nat.sub_add_cancel hL.le, Nat.mod_self, List.getElem?_eq_getElem (by omega)]
  rfl

/-- The side and the number of a slot. -/
theorem spot_side {s h : ℕ} {A : F14.Side} (hs : s < L.length) (he : P1193.spot ⟨a - 1, L.length - a - 1⟩ s = some (A, h)) :
    ((frameAt L 0 a).sideList A)[h]? = L[s]? := by
  rw [spot_eq] at he
  split_ifs at he with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [frame_left ha hL _ (by omega)]
    congr 1; omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [frame_right ha hL _ (by omega)]
    congr 1; omega

theorem spot_some {s : ℕ} (h0 : s ≠ 0) (h1 : s ≠ a) (hs : s < L.length) : ∃ A h, P1193.spot ⟨a - 1, L.length - a - 1⟩ s = some (A, h) := by
  rw [spot_eq]
  split_ifs with h2 h3
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · omega

end frame

variable {k : ℕ} {x : FiniteSample k}

theorem trace_old (e : List ℕ) (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)} (ho : OldBoundary e z.disk)
    {ev : PeelEvent (ST1.representative x.1.1)} (h : ev ∈ peelTrace x fuel z) : OldBoundary e ev.child := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at h
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at h
    | some b =>
      simp only [peelTrace, hn, List.mem_cons] at h
      have hb := nextPeel_some hn
      rcases h with rfl | h
      · obtain ⟨f, hf, he⟩ := (P659.event_sub hb).1
        exact oldBoundary_sub ho hf he
      · exact ih (oldBoundary_after hb ho) h

/-- A number of the rim which is not on the rim of the detached disk is off this disk. -/
theorem off_of_not_mem {e : List ℕ} {C : EmbeddedDisk (ST1.representative x.1.1)} (h : OldBoundary e C) {t : ℕ} (ht : t ∈ e)
    (h' : t ∉ C.boundary) : Off C t := by
  intro a hat
  obtain ⟨i, h1, h2⟩ := (h a (hat ▸ ht)).lt
  exact h' ((boundary_mem C).2 ⟨i, h1, a, h2, hat⟩)

variable {D : EmbeddedDisk (ST1.representative x.1.1)} {a : ℕ}

/-- **The slot lookup.** -/
theorem spot_child (hi : Function.Injective D.dart) (ha : 0 < a) (hL : a < D.boundary.length) {i : ℕ} {ev}
    (hev : (routeTrace x D 0 a)[i]? = some ev) {A : F14.Side} {j : ℕ} (hst : ev.step = .bridge A j) {s : ℕ} (hs : s < D.boundary.length) :
    let q : P1193.Word := (⟨a - 1, D.boundary.length - a - 1⟩, (routeTrace x D 0 a).map (·.step))
    (∀ s', childSpot q i s = some s' → s' < ev.child.filling.1 ∧ ev.child.boundary[s']? = D.boundary[s]?) ∧
    (childSpot q i s = none → D.boundary[s] ∉ ev.child.boundary) := by
  intro q
  have hnd := boundary_nodup D hi
  have hF := frame_lengths ha hL
  have hfv : (frameAt D.boundary 0 a).Valid := frameAt_valid _ hnd (by omega) hL (by omega)
  have ho : OldBoundary D.boundary D := oldBoundary_of_subset hi fun _ h => h
  have hmem : ∀ A, ∀ m, m < ((frameAt D.boundary 0 a).sideList A).length → ((frameAt D.boundary 0 a).sideList A)[m]? ≠ none ∧
      ∀ t, ((frameAt D.boundary 0 a).sideList A)[m]? = some t → t ∈ D.boundary := by
    intro A m hm
    refine ⟨by rw [List.getElem?_eq_getElem hm]; simp, fun t ht => ?_⟩
    have hl : ((frameAt D.boundary 0 a).lengths).get A = ((frameAt D.boundary 0 a).sideList A).length := P1230.lengths_get _ _
    rw [hF] at hl
    cases A with
    | left =>
      rw [frame_left ha hL m (by change a - 1 = _ at hl; omega)] at ht
      exact List.mem_of_getElem? ht
    | right =>
      rw [frame_right ha hL m (by change D.boundary.length - a - 1 = _ at hl; omega)] at ht
      exact List.mem_of_getElem? ht
  have hp : SidePrefix D.boundary (frameAt D.boundary 0 a) (frameAt D.boundary 0 a).lengths := by
    intro A
    rw [P1230.lengths_get]
    exact ⟨le_rfl, fun m hm => ⟨fun _ => hm, fun _ => (hmem A m hm).2 _ (List.getElem?_eq_getElem hm)⟩⟩
  obtain ⟨y, h1, h2, h3, h4⟩ := P1230.trace_state D.boundary (frameAt D.boundary 0 a).sideList _ ⟨D, frameAt D.boundary 0 a⟩ _ ho hp
    (fun _ _ _ => rfl) i ev hev
  have hb := bridgeBoundaries_of k x y ev h1 A j hst
  rw [show (frameAt D.boundary 0 a).lengths = q.1 from hF] at h2 h3 h4
  change runLengths q.1 (q.2.take i) = _ at h2
  change SidePrefix _ _ (P1230.kept q.1 q.1 q.2 i) at h3
  change ∀ s, ∀ m < (P1230.kept q.1 q.1 q.2 i).get s, _ at h4
  have hq : q.2[i]? = some (.bridge A j) := by
    change ((routeTrace x D 0 a).map (·.step))[i]? = _
    rw [List.getElem?_map, hev, ← hst]; rfl
  have hj : j + 2 ≤ (y.frame.sideList A).length := by
    have h5 := h1.2.2.2.1
    rw [hst] at h5
    unfold lengthStep at h5
    dsimp only at h5
    rw [P1230.lengths_get] at h5
    by_contra hn
    rw [ite_eq_right hn] at h5
    cases h5
  have hcl : ev.child.filling.1 = j := by
    rw [← boundary_length ev.child, hb]
    cases A <;> simp [bridgeList] <;> omega
  have hd : y.frame.lengths.get A = (y.frame.sideList A).length := P1230.lengths_get _ _
  have key : ∀ m, (y.frame.sideList A).length - j ≤ m → m < (P1230.kept q.1 q.1 q.2 i).get A →
      ev.child.boundary[match (generalizing := false) A with | .left => y.frame.lengths.left - 1 - m | .right => m - (y.frame.lengths.right - j)]? =
        ((frameAt D.boundary 0 a).sideList A)[m]? := by
    intro m hm hm'
    have hm2 : m < (y.frame.sideList A).length := hm'.trans_le (h3 A).1
    rw [← h4 A m hm', hb]
    cases A with
    | left =>
      change ((y.frame.left.drop (y.frame.left.length - j)).reverse)[y.frame.left.length - 1 - m]? = y.frame.left[m]?
      change y.frame.left.length - j ≤ m at hm
      change m < y.frame.left.length at hm2
      change j + 2 ≤ y.frame.left.length at hj
      rw [List.getElem?_reverse (by simp; omega), List.getElem?_drop]
      congr 1
      simp
      omega
    | right =>
      change (y.frame.right.drop (y.frame.right.length - j))[m - (y.frame.right.length - j)]? = y.frame.right[m]?
      change y.frame.right.length - j ≤ m at hm
      rw [List.getElem?_drop]
      congr 1
      omega
  constructor
  · intro s' hs'
    unfold childSpot at hs'
    simp only [hq, h2] at hs'
    cases hsp : P1193.spot q.1 s with
    | none => simp [hsp] at hs'
    | some p =>
      obtain ⟨B, m⟩ := p
      simp only [hsp] at hs'
      split_ifs at hs' with hc
      obtain ⟨rfl, h5, h6⟩ := hc
      rw [hd] at h5
      have h7 := key m h5 h6
      have h8 := spot_side ha hL hs hsp
      simp only [Option.some.injEq] at hs'
      rw [h8] at h7
      have h9 : ev.child.boundary[s']? = D.boundary[s]? := by rw [← hs']; exact h7
      refine ⟨?_, h9⟩
      rw [List.getElem?_eq_getElem hs] at h9
      obtain ⟨h10, -⟩ := List.getElem?_eq_some_iff.1 h9
      rwa [boundary_length] at h10
  · intro hs' hmem'
    rw [hb, P1230.mem_bridgeList] at hmem'
    obtain ⟨m, h5, h6⟩ := hmem'
    obtain ⟨p, r⟩ := List.getElem?_eq_some_iff.1 h6
    have h7 : m < (P1230.kept q.1 q.1 q.2 i).get A := ((h3 A).2 m p).1 (by rw [r]; exact List.getElem_mem hs)
    have h8 := (h4 A m h7).symm.trans h6
    have h9 : (frameAt D.boundary 0 a).target ∉ (frameAt D.boundary 0 a).sideList A ∧ (frameAt D.boundary 0 a).active ∉ (frameAt D.boundary 0 a).sideList A := by
      have h10 := hfv
      unfold SlotFrame.Valid SlotFrame.slots at h10
      cases A <;> simp [List.nodup_append] at h10
      · exact ⟨h10.1.1, fun h => (h10.2.2.2 _ h).1 rfl⟩
      · exact ⟨h10.1.2.2, h10.2.2.1.1⟩
    have h11 := List.mem_of_getElem? h8
    have h12 : s ≠ 0 := fun h => h9.2 (by rw [frame_active ha hL]; subst h; exact h11)
    have h13 : s ≠ a := fun h => h9.1 (by rw [frame_target ha hL]; subst h; exact h11)
    obtain ⟨B, m', h14⟩ := spot_some ha hL h12 h13 hs
    have h15 := spot_side ha hL hs h14
    rw [List.getElem?_eq_getElem hs] at h15
    obtain ⟨rfl, rfl⟩ := P1230.sides_disjoint hfv h8 h15
    unfold childSpot at hs'
    have h16 : P1193.spot q.1 s = some (A, m) := h14
    simp only [hq, h2, h16] at hs'
    rw [ite_eq_left ⟨trivial, by rw [hd]; exact h5, h7⟩] at hs'
    cases hs'

end CriticalFK.P1589
