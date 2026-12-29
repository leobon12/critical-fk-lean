import CriticalFK.P1646Ring
import CriticalFK.P1232Slots
import CriticalFK.P1172Caller
import CriticalFK.P965Plan

/-! P1646: the ring of a step, the place of the new active slot, and `P965.Gap5`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1646
open I01 S03 P872

section face
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
  {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}

/-- The label of the active edge, seen from the ring, is not on the survivor. -/
theorem root_off (hz : Function.Injective z.disk.dart) {C E : EmbeddedDisk (ST1.representative x.1.1)} {j}
    (h : FacePanelIdentification x z s runs C E j) :
    sideNumber (z.disk.dart (j (.inl (.inr true)))) ∉ E.boundary := by
  rw [P656.boundary_mem]
  rintro ⟨i, -, d, -, hd⟩
  rw [h.2.2] at hd
  simpa using j.injective (hz (P656.sideNumber_injective hd))

/-- **The ring of a step.** -/
theorem face_ring (hz : Function.Injective z.disk.dart) (hs : e.step = .face s runs)
    (h : EmbeddedFace x z s runs e.child e.after.disk) (hp : 0 < z.disk.filling.1) :
    ∃ ρ, ρ ∉ e.after.disk.boundary ∧ Ring (facePanel x z e) (!decide (s = .left)) runs.length runs.sum
      (fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0)
      (fun r => e.child.boundary[(runs.sum - r) % runs.sum]?.getD 0) := by
  obtain ⟨hpos, hsum, hq, e₀, h1, h2, h3, -⟩ := h
  have hx : ∃ j, FacePanelIdentification x z s runs e.child e.after.disk j := ⟨e₀, h1, h2, h3⟩
  have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length,
      (fun i => if s = .left then ((runWord s runs).take (i.val+1)).count true - 1
        else runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1)),
      (fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i,(runWord s runs)[i]))))),
      (fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map
        (fun b => sideNumber (z.disk.dart (hx.choose b)))),
      (fun i => (runWord s runs)[i])⟩ := by
    unfold facePanel
    rw [hs]
    exact dite_eq_left hx
  have hj := hx.choose_spec
  set j := hx.choose
  refine ⟨sideNumber (z.disk.dart (j (.inl (.inr true)))), root_off hz hj, ?_⟩
  rw [hF]
  have R1 := ranks_ct (runWord s runs) true
  have R2 := ranks_ct (runWord s runs) false
  rw [P490.run_true] at R1
  rw [P490.run_false] at R2
  have hlt (i : ℕ) : ((runWord s runs).take i).count true - 1 < runs.length := by
    have := number_lt (runWord s runs) i (by rw [P490.run_true]; exact hpos)
    rwa [P490.run_true] at this
  refine ⟨_, _, R1, R2, fun i hi => ?_, fun i i' hij => ?_, fun i hk => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := number_true i hi
    cases s <;> simp [h1]
  · have h1 := number_mono (runWord s runs) (show i.val ≤ i'.val from hij)
    cases s
    · simpa using h1
    · simpa using Nat.sub_le_sub_left h1 (runs.length - 1)
  · have := hlt (i.val + 1)
    dsimp only
    split_ifs <;> omega
  · replace hi : (runWord s runs)[i] = true := hi
    have h4 := R1.lt i hi
    dsimp only
    rw [P490.ring_base_true hi]
    split_ifs with h0
    · rfl
    · rw [Option.map_map, ← label_get e.after.disk (by omega)]
      congr 1; funext d
      exact congrArg sideNumber (hj.2.2 d).symm
  · replace hi : (runWord s runs)[i] = false := hi
    have h4 := R2.lt i hi
    dsimp only
    rw [P490.ring_base_false hi, Option.map_map, hsum, ← label_get e.child (Nat.mod_lt _ (by omega))]
    congr 1; funext d
    exact congrArg sideNumber (hj.2.1 d).symm

/-- The new slots of the survivor are exactly its first ones. -/
theorem new_slots (hx : Exact z.disk) (hz : Function.Injective z.disk.dart) (hE : Function.Injective e.after.disk.dart)
    (h : EmbeddedFace x z s runs e.child e.after.disk) (hp : 0 < z.disk.filling.1) {m v : ℕ}
    (hm : e.after.disk.boundary[m]? = some v) : v ∉ z.disk.boundary ↔ m + 1 < runs.length := by
  obtain ⟨hpos, hsum, hq, j, h1, h2, h3, -⟩ := h
  have hj : FacePanelIdentification x z s runs e.child e.after.disk j := ⟨h1, h2, h3⟩
  have hmq : m < e.after.disk.filling.1 := by
    rw [← P656.boundary_length]; exact (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨a, ha⟩ := P490.bd_exists e.after.disk.filling.2 (by omega) m
  have hv : sideNumber (e.after.disk.dart a) = v := by
    have := label_get e.after.disk hmq
    rw [ha, hm] at this
    exact Option.some.inj this
  constructor
  · intro hn
    have hb : v ∈ e.after.disk.boundary := List.mem_of_getElem? hm
    obtain ⟨i, b, hb1, hb2⟩ := ((P1312.face_labels hx hj).2 hb).resolve_left hn
    rcases P490.base_cases i b hb1 with ⟨-, -, rfl⟩ | ⟨hi, h0, a', ha', rfl⟩ | ⟨-, a', -, rfl⟩
    · exact absurd (hb2 ▸ hb) (root_off hz hj)
    · rw [← h3, ← hv] at hb2
      obtain rfl := hE (P656.sideNumber_injective hb2)
      have h4 := P490.ct_lt hi
      rw [P490.run_true] at h4
      have := P490.bd_inj _ hmq (by omega) (ha.trans ha'.symm)
      omega
    · rw [← hv, h3] at hb2
      simpa using j.injective (hz (P656.sideNumber_injective hb2))
  · intro hn hb
    obtain ⟨i, hi1, hi2⟩ := P490.ct_surj (w := runWord s runs) (b := true) (c := m + 1)
      (by rw [P490.run_true]; exact hn)
    have hi : faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i = some (.inl (.inl (.inr a))) := by
      rw [P490.ring_base_true hi1, hi2, ite_eq_right (by omega), Nat.add_sub_cancel, ha]; rfl
    obtain ⟨i, -, hi⟩ := P490.next_base ⟨i, hi⟩
    obtain ⟨d, hd, hd'⟩ := P1312.mem_boundary.1 hb
    rw [← hv, h3] at hd'
    obtain rfl := hz (P656.sideNumber_injective hd')
    refine P1312.next_uncrossed hd ?_
    rw [← h1.2.1, hi, ← h1.2.2.1]
    trivial
end face

/-- Neighbours in a cyclic list. -/
theorem neighbours {B r : List ℕ} {a b : ℕ} (hB : B.Nodup) (h : B ~r a :: b :: r) :
    (∀ m, m + 1 < B.length → B[m]? = some a → B[m+1]? = some b) ∧
    ∀ m, B[m+1]? = some b → B[m]? = some a := by
  obtain ⟨t, ht⟩ := h
  have hlen : B.length = r.length + 2 := by rw [← List.length_rotate (l := B) (n := t), ht]; rfl
  have h0 : B[(0 + t) % B.length]? = some a := by
    rw [← List.getElem?_rotate (by omega), ht]; rfl
  have h1 : B[(1 + t) % B.length]? = some b := by
    rw [← List.getElem?_rotate (by omega), ht]; rfl
  have inj {i j : ℕ} {v} (hi : B[i]? = some v) (hj : B[j]? = some v) : i = j :=
    (hB.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1).1 (hi.trans hj.symm)
  have hs : (1 + t) % B.length = if (0 + t) % B.length + 1 = B.length then 0 else (0 + t) % B.length + 1 := by
    rw [show 1 + t = (0 + t) + 1 by omega, Nat.add_mod_eq_ite, Nat.mod_eq_of_lt (show 1 < B.length by omega)]
    have := Nat.mod_lt (0 + t) (show 0 < B.length by omega)
    split_ifs <;> omega
  constructor
  · intro m hm h
    have := inj h h0
    rw [ite_eq_right (by omega)] at hs
    rw [this, ← hs]; exact h1
  · intro m h
    have := inj h h1
    split_ifs at hs
    · omega
    · rw [show m = (0 + t) % B.length by omega]; exact h0

/-- **The new active slot.** -/
theorem active_place {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
    {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ} (hx : Exact z.disk)
    (hv : IsPeelEvent x z e) (hs : e.step = .face s runs) (hn : 2 ≤ runs.length) :
    e.after.frame.active = e.after.disk.boundary[if s = .left then 0 else runs.length - 2]?.getD 0 := by
  have hF := P1172.event_face hv hs
  obtain ⟨hz, hw, happ, -, hm⟩ := hv
  have hp := P874.valid_pos hz
  have new {m v} := new_slots (m := m) (v := v) hx hz.1 hw.1 hF hp
  have hq := hF.2.2.1
  have hlen := P656.boundary_length e.after.disk
  have hnd := P656.boundary_nodup _ hw.1
  rw [hs] at hm
  cases hi : e.instruction with
  | bridge => rw [hi] at hm; exact hm.elim
  | face s' d rep c =>
  rw [hi] at hm happ
  obtain ⟨rfl, rfl, -, hrep, -⟩ := hm
  obtain ⟨-, i, hi⟩ := hw.2
  have hrot : e.after.disk.boundary ~r e.after.frame.slots.reverse := ⟨i, hi.symm⟩
  simp only [S08.applySlot, S08.faceSlots] at happ
  rw [ite_eq_right (fun h => by rw [ite_eq_left h] at happ; cases happ), ite_eq_right (by omega)] at happ
  split_ifs at happ with g
  obtain ⟨a, ha, hfr⟩ := Option.bind_eq_some_iff.mp happ
  replace hfr := Option.some.inj hfr
  have hact : e.after.frame.active = a := by rw [← hfr]; cases s <;> rfl
  rw [hact]
  obtain ⟨ha1, ha2⟩ := hrep a (List.mem_of_getLast? ha)
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ha1
  have hm1 := (new hm).1 ha2
  have old {v} (h : v ∈ z.frame.slots) : v ∈ z.disk.boundary := P1232.slots_mem hz h
  cases s with
  | left =>
    -- the slot before the active one is old
    obtain ⟨u, v, huv⟩ : ∃ u v, z.frame.target :: z.frame.right = u ++ [v] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
    have hvo : v ∈ z.disk.boundary := old (by
      have : v ∈ z.frame.target :: z.frame.right := by rw [huv]; simp
      rcases List.mem_cons.1 this with h | h <;> simp [S08.SlotFrame.slots, h])
    have h1 : ∃ r, e.after.disk.boundary ~r v :: a :: r := by
      refine ⟨(z.frame.left ++ rep.dropLast).reverse ++ u, hrot.trans ?_⟩
      have h2 : e.after.frame.slots.reverse =
          (z.frame.right ++ [a] ++ (z.frame.left ++ rep.dropLast).reverse) ++ [z.frame.target] := by
        rw [← hfr]
        simp [S08.SlotFrame.slots, S08.SlotFrame.replace, S08.SlotFrame.sideList]
      rw [h2]
      refine List.isRotated_append.trans ?_
      have h3 : [z.frame.target] ++ (z.frame.right ++ [a] ++ (z.frame.left ++ rep.dropLast).reverse) =
          u ++ (v :: a :: (z.frame.left ++ rep.dropLast).reverse) := by
        have : [z.frame.target] ++ (z.frame.right ++ [a] ++ (z.frame.left ++ rep.dropLast).reverse) =
          (z.frame.target :: z.frame.right) ++ ([a] ++ (z.frame.left ++ rep.dropLast).reverse) := by simp
        rw [this, huv]; simp
      rw [h3]
      exact List.isRotated_append
    obtain ⟨r, h1⟩ := h1
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · rw [ite_eq_left rfl, hm]; rfl
    · exfalso
      have := (neighbours hnd h1).2 (m - 1) (by rw [Nat.sub_add_cancel h0]; exact hm)
      exact (new this).2 (by omega) hvo
  | right =>
    obtain ⟨v, u, huv⟩ : ∃ v u, z.frame.left.reverse ++ [z.frame.target] = v :: u :=
      List.exists_cons_of_ne_nil (by simp)
    have hvo : v ∈ z.disk.boundary := old (by
      have : v ∈ z.frame.left.reverse ++ [z.frame.target] := by rw [huv]; simp
      rcases List.mem_append.1 this with h | h
      · simp [S08.SlotFrame.slots, List.mem_reverse.1 h]
      · simp [S08.SlotFrame.slots, List.mem_singleton.1 h])
    have h1 : e.after.disk.boundary ~r a :: v :: (u ++ (z.frame.right ++ rep.dropLast)) := by
      refine hrot.trans ?_
      have h2 : e.after.frame.slots.reverse =
          (z.frame.right ++ rep.dropLast) ++ (a :: (z.frame.left.reverse ++ [z.frame.target])) := by
        rw [← hfr]
        simp [S08.SlotFrame.slots, S08.SlotFrame.replace, S08.SlotFrame.sideList]
      rw [h2, huv]
      exact List.isRotated_append
    rcases Nat.lt_or_ge (m + 2) runs.length with h0 | h0
    · exfalso
      exact (new ((neighbours hnd h1).1 m (by omega) hm)).2 (by omega) hvo
    · rw [ite_eq_right (by simp), show runs.length - 2 = m by omega, hm]; rfl

theorem face_places : P965.FacePlaces := by
  intro x n i z e s runs hst he hs
  obtain ⟨c, hc⟩ := P1312.caller_of_state (Option.isSome_iff_exists.2 ⟨z, hst⟩)
  obtain ⟨z', hz', hv, hx, -⟩ := step_data hc he
  cases hst.symm.trans hz'
  have hF := P1172.event_face hv hs
  obtain ⟨ρ, hρ, H⟩ := face_ring hv.1.1 hs hF (P874.valid_pos hv.1)
  refine ⟨⟨ρ, hρ, fun lo hi h1 h2 => ⟨?_, ?_⟩⟩, H.before_all hF.1, active_place hx hv hs⟩
  · rw [H.outer h1 h2]
    cases s <;> rfl
  · rw [H.inner lo hi]
    cases s <;> rfl

theorem Gap5_of : CriticalFK.P965.Gap5 := ⟨central_places, face_places⟩

end CriticalFK.P1646
#print axioms CriticalFK.P1646.Gap5_of
