import CriticalFK.P656Trace
import CriticalFK.P656Boundary

/-! P656: invariants at every start window and every fan address. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03

variable {k : ℕ} {x : FiniteSample k}

theorem valid_active {z : PeelState (ST1.representative x.1.1)}
    (h : z.Valid) : z.frame.active ∈ z.disk.boundary := by
  obtain ⟨_, _, i, hi⟩ := h
  have hm : z.frame.active ∈ z.frame.slots.reverse := by
    simp [S08.SlotFrame.slots]
  rw [hi, List.mem_rotate] at hm
  exact hm

theorem last_event {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : a ∈ l := by
  cases l with
  | nil => cases h
  | cons b bs =>
    rw [List.getLast?_eq_some_getLast (by simp)] at h
    cases h
    exact List.getLast_mem _

/-- Invariants needed to interpret the source and target as occurrences. -/
def CallerValid (c : FanCaller (ST1.representative x.1.1)) : Prop :=
  Function.Injective c.disk.dart ∧
  (∀ t ∈ c.eligible, t ∈ c.disk.boundary) ∧
  (c.sourceIndex < c.disk.filling.1 ∨ c.disk.filling.1 = 0)

theorem fresh_valid (D : EmbeddedDisk (ST1.representative x.1.1))
    (hD : Function.Injective D.dart) (pos : Bool) :
    CallerValid (freshCaller x D pos) := by
  refine ⟨hD, fun _ h => h, ?_⟩
  rcases Nat.eq_zero_or_pos D.filling.1 with hp | hp
  · exact .inr hp
  · left
    simpa [freshCaller, cyclicSlot, hp] using
      Nat.mod_lt ⌊sourceSeed x.2 D.key * D.filling.1⌋₊ hp

theorem CallerValid.active {c : FanCaller (ST1.representative x.1.1)}
    (h : CallerValid c) (hp : 0 < c.disk.filling.1) :
    c.active ∈ c.disk.boundary := by
  have hi : c.sourceIndex < c.disk.filling.1 := h.2.2.resolve_right (by omega)
  have hb := boundary_get c.disk hi
  have hv : c.active = sideNumber (c.disk.dart (slotDart c.disk hp c.sourceIndex)) := by
    simp only [FanCaller.active, hb, Option.getD_some]
  rw [hv]
  exact List.mem_of_getElem? hb

theorem target_spec {c : FanCaller (ST1.representative x.1.1)} {t : ℕ}
    (h : c.target x = some t) : t ∈ c.eligible ∧ t ≠ c.active := by
  unfold FanCaller.target at h
  split_ifs at h with he
  obtain ⟨v, hv, hv', hv''⟩ := Nat.find_spec he
  rw [h] at hv
  cases hv
  exact ⟨hv', hv''⟩

theorem target_perimeter {c : FanCaller (ST1.representative x.1.1)}
    (h : CallerValid c) (ht : (c.target x).isSome) : 2 ≤ c.disk.filling.1 := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ht
  have hs := target_spec ht
  have htm := h.2.1 t hs.1
  have hp : 0 < c.disk.filling.1 := by
    rw [← boundary_length c.disk]
    exact List.length_pos_of_mem htm
  have ham := h.active hp
  have hlen : 2 ≤ c.disk.boundary.length := by
    have hi := List.idxOf_lt_length_iff.mpr htm
    have hj := List.idxOf_lt_length_iff.mpr ham
    have hne : c.disk.boundary.idxOf t ≠ c.disk.boundary.idxOf c.active := by
      intro he
      have h1 := List.getElem?_idxOf htm
      have h2 := List.getElem?_idxOf ham
      rw [he, h2] at h1
      exact hs.2 (Option.some.inj h1).symm
    omega
  rwa [boundary_length] at hlen

theorem detached_valid {c : FanCaller (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)}
    (ha : a ∈ callerTrace x c) : CallerValid (detachedCaller x c a) := by
  have hc := trace_child_injective c ha
  unfold detachedCaller
  cases a.step
  · dsimp only
    split_ifs
    · exact fresh_valid a.child hc false
    · refine ⟨hc, ?_, ?_⟩
      · intro t ht
        exact of_decide_eq_true (List.mem_filter.mp ht).2
      · exact (Nat.eq_zero_or_pos a.child.filling.1).symm
  · exact fresh_valid a.child hc true

theorem terminal_valid {c d : FanCaller (ST1.representative x.1.1)}
    (hc : CallerValid c) (hd : terminalCaller x c = some d) : CallerValid d := by
  unfold terminalCaller at hd
  cases ht : c.target x with
  | none => simp [ht] at hd
  | some t =>
    simp only [ht, bind, Option.bind] at hd
    cases hl : (callerTrace x c).getLast? with
    | none =>
      simp only [hl, Option.map_none, Option.getD_none] at hd
      split_ifs at hd with he
      cases hd
      refine ⟨hc.1, fun u hu => (of_decide_eq_true (List.mem_filter.mp hu).2).2, ?_⟩
      have hp : 0 < c.disk.filling.1 := lt_of_lt_of_le (by decide : 0 < 2)
        (target_perimeter hc (by simp [ht]))
      left
      rw [← boundary_length]
      exact List.idxOf_lt_length_iff.mpr (hc.active hp)
    | some a =>
      simp only [hl, Option.map_some, Option.getD_some] at hd
      split_ifs at hd with he
      cases hd
      have ha := last_event hl
      unfold callerTrace at ha
      rw [ht] at ha
      obtain ⟨z, hz⟩ := trace_event _ _ ha
      refine ⟨hz.2.1.1, fun u hu => (of_decide_eq_true (List.mem_filter.mp hu).2).2, Or.inl ?_⟩
      rw [← boundary_length]
      exact List.idxOf_lt_length_iff.mpr (valid_active hz.2.1)

theorem child_valid {c d : FanCaller (ST1.representative x.1.1)}
    (hc : CallerValid c) (hd : d ∈ callerChildren x c) : CallerValid d := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map,
    Option.mem_toList] at hd
  rcases hd with ⟨a, ha, rfl⟩ | hd
  · exact detached_valid ha
  · exact terminal_valid hc hd

theorem descend_valid {c d : FanCaller (ST1.representative x.1.1)} (a : List ℕ)
    (hc : CallerValid c) (hd : descendCaller x c a = some d) : CallerValid d := by
  induction a generalizing c with
  | nil => cases hd; exact hc
  | cons i a ih =>
    simp only [descendCaller, Option.bind_eq_some_iff] at hd
    obtain ⟨e, he, hd⟩ := hd
    exact ih (child_valid hc (List.mem_of_getElem? he)) hd

theorem fan_valid (D : S08.Filling) (J : JoinedDisk D.1 D.2)
    (u : Seeds) (w : Option (ℕ × ℕ)) (a : List ℕ) {c}
    (hc : S48.fanFrom J u w a = some c) : CallerValid (x := S48.seeded J u) c := by
  apply descend_valid a _ hc
  have hi : Function.Injective J.interior.dart := by
    intro a b h
    exact Sum.inl.inj (Sum.inl.inj (J.darts.symm.injective h))
  cases w with
  | none => exact fresh_valid (x := S48.seeded J u) J.interior hi true
  | some w =>
    refine ⟨hi, ?_, (Nat.eq_zero_or_pos D.1).symm⟩
    intro t ht
    exact List.mem_of_mem_take (List.mem_of_mem_drop ht)

theorem fan_reroot (D : S08.Filling) (J : JoinedDisk D.1 D.2)
    (u : Seeds) (w : Option (ℕ × ℕ)) (a : List ℕ) {c}
    (hc : S48.fanFrom J u w a = some c)
    (ht : (c.target (S48.seeded J u)).isSome) :
    ∃ (E : S08.Filling) (r : DiskDart E.2 ≃ DiskDart c.disk.filling.2),
      2 ≤ E.1 ∧ S48.IsReroot E c.disk.filling c.sourceIndex r := by
  obtain ⟨E, r, hr⟩ := P480.rer_exists c.sourceIndex c.disk.filling
  exact ⟨E, r, hr.1 ▸ target_perimeter (fan_valid D J u w a hc) ht, hr⟩

end CriticalFK.P656
