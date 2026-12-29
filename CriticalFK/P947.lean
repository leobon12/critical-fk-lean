import CriticalFK.P872Disk
import CriticalFK.P656Boundary
import CriticalFK.P490Disk
import CriticalFK.P558Plan

/-! P947: physical birth keys. For a positive disk of the fan the set of its darts and the set of its
boundary darts determine each other: a boundary dart is a dart whose triangle lies outside, and
every dart is reached from the boundary by flips and by turns in inner triangles. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P947
open I01 S03 P490 P558

section disks
variable {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M}

/-- An exact disk follows the triangles of the map at every dart off its boundary. -/
theorem next_off (hD : P872.Exact D) {a : DiskDart D.filling.2} (ha : ¬ Slot D.filling.2 a) :
    D.dart (diskNext D.filling.2 a) = tutteNext M (D.dart a) := by
  obtain ⟨h3, h | h | h⟩ := triangle ha
  · exact hD.2.2 a h.1
  · exact hD.2.2 a h.1
  · have h1 := hD.2.2 _ h.2.1
    have h2 := hD.2.2 _ h.2.2
    rw [h3, h1] at h2
    rw [h2, P70.tutteNext_cube]

/-- The triangle behind a boundary dart is outside of the disk. -/
theorem slot_outer (hD : P872.Exact D) (hi : Function.Injective D.dart) {a : DiskDart D.filling.2}
    (ha : Slot D.filling.2 a) : tutteNext M (D.dart a) ∉ range D.dart := by
  rintro ⟨b, hb⟩
  have hb' : ¬ Slot D.filling.2 b := by
    intro h
    refine h.uncrossed ((hD.2.1 b).2 ?_)
    cases hq : D.dart a with
    | inl t => exact absurd ((hD.2.1 a).2 ⟨t, hq⟩) ha.uncrossed
    | inr q => exact ⟨_, by rw [hb, hq]; rfl⟩
  have h1 := next_off hD hb'
  have h2 := next_off hD fun h => hb' (slot_of_next h)
  rw [h1, hb, P70.tutteNext_cube] at h2
  have h3 := hi h2
  rw [← h3] at ha
  exact hb' (slot_of_next (slot_of_next ha))

theorem mem_boundary {v : ℕ} :
    v ∈ D.boundary ↔ ∃ a, Slot D.filling.2 a ∧ sideNumber (D.dart a) = v := by
  rw [P656.boundary_mem]
  constructor
  · rintro ⟨i, -, a, ha, h⟩
    exact ⟨a, ⟨i, ha⟩, h⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, hi, ha⟩ := ha.lt
    exact ⟨i, hi, a, ha, h⟩

theorem boundary_sub (hD : P872.Exact D) (hi : Function.Injective D.dart) (hE : P872.Exact E)
    (h : range D.dart = range E.dart) {v : ℕ} (hv : v ∈ D.boundary) : v ∈ E.boundary := by
  obtain ⟨a, ha, rfl⟩ := mem_boundary.1 hv
  obtain ⟨b, hb⟩ : D.dart a ∈ range E.dart := h ▸ mem_range_self a
  refine mem_boundary.2 ⟨b, ?_, by rw [hb]⟩
  by_contra hs
  refine slot_outer hD hi ha ?_
  rw [h, ← hb, ← next_off hE hs]
  exact mem_range_self _

theorem sorted_perm {l l' : List ℕ} (h : l.Perm l') :
    l.mergeSort (· ≤ ·) = l'.mergeSort (· ≤ ·) := by
  have hs (l : List ℕ) : (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) l
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    (hs l) (hs l') ((List.mergeSort_perm l _).trans (h.trans (List.mergeSort_perm l' _).symm))

theorem key_eq (hD : P872.Exact D) (hi : Function.Injective D.dart) (hE : P872.Exact E)
    (hj : Function.Injective E.dart) (hp : 0 < D.filling.1) (hq : 0 < E.filling.1)
    (hb : D.blue = E.blue) (h : range D.dart = range E.dart) : D.key = E.key := by
  have hm : D.boundary.Perm E.boundary :=
    (List.perm_ext_iff_of_nodup (P656.boundary_nodup D hi) (P656.boundary_nodup E hj)).2
      fun v => ⟨boundary_sub hD hi hE h, boundary_sub hE hj hD h.symm⟩
  simp only [EmbeddedDisk.key, hb, Nat.ne_of_gt hp, Nat.ne_of_gt hq, ite_false, sorted_perm hm]

theorem range_sub (hD : P872.Exact D) (hE : P872.Exact E) (hi : Function.Injective D.dart)
    (h : ∀ v, v ∈ D.boundary ↔ v ∈ E.boundary) : range D.dart ⊆ range E.dart := by
  have hs : ∀ a, Slot D.filling.2 a → D.dart a ∈ range E.dart := by
    intro a ha
    obtain ⟨b, -, hb⟩ := mem_boundary.1 ((h _).1 (mem_boundary.2 ⟨a, ha, rfl⟩))
    exact ⟨b, P656.sideNumber_injective hb⟩
  rintro _ ⟨a, rfl⟩
  refine P490.connected D.filling.2 (S := fun a => D.dart a ∈ range E.dart)
    (fun a ha => hs a ⟨0, ha⟩) ?_ ?_ a
  · rintro a ⟨b, hb⟩
    by_cases ha : Slot D.filling.2 a
    · exact hs _ ha.next
    · have hb' : ¬ Slot E.filling.2 b := by
        intro hb'
        obtain ⟨c, hc, he⟩ := mem_boundary.1 ((h _).2 (mem_boundary.2 ⟨b, hb', rfl⟩))
        rw [hb] at he
        exact ha (hi (P656.sideNumber_injective he) ▸ hc)
      exact ⟨diskNext _ b, by rw [next_off hE hb', next_off hD ha, hb]⟩
  · rintro a ⟨b, hb⟩
    exact ⟨diskFlip _ b, by rw [hE.1, hD.1, hb]⟩

theorem triangles_sub (hE : P872.Exact E) (h : range D.dart = range E.dart) :
    D.triangles ⊆ E.triangles := by
  rintro q ⟨a, -, t, ht, hq⟩
  obtain ⟨b, hb⟩ : D.dart a ∈ range E.dart := h ▸ mem_range_self a
  exact ⟨b, fun i _ => P872.crossed_off ((hE.2.1 b).2 ⟨t, hb.trans ht⟩) i, t, hb.trans ht, hq⟩

theorem cell_eq (hD : P872.Exact D) (hE : P872.Exact E) (hp : 0 < D.filling.1)
    (hq : 0 < E.filling.1) (h : range D.dart = range E.dart) : D.cell = E.cell := by
  have h1 : D.flags = E.flags := by
    unfold EmbeddedDisk.flags
    rw [(triangles_sub hE h).antisymm (triangles_sub hD h.symm)]
  have h2 : D.edgeSkeleton = E.edgeSkeleton := by
    unfold EmbeddedDisk.edgeSkeleton
    rw [← biUnion_range (f := D.dart) (g := tutteSideTrace M), h, biUnion_range]
  simp only [EmbeddedDisk.cell, h1, h2, Nat.ne_of_gt hp, Nat.ne_of_gt hq, false_and]

/-- Two positive disks with one key have one color and one physical cell. -/
theorem of_key (hD : P872.Exact D) (hi : Function.Injective D.dart) (hE : P872.Exact E)
    (hj : Function.Injective E.dart) (hp : 0 < D.filling.1) (hq : 0 < E.filling.1)
    (h : D.key = E.key) : D.blue = E.blue ∧ D.cell = E.cell := by
  simp only [EmbeddedDisk.key, List.cons.injEq] at h
  have hm : ∀ v, v ∈ D.boundary ↔ v ∈ E.boundary := fun v => by
    rw [← (List.mergeSort_perm D.boundary (· ≤ ·)).mem_iff, h.2.2,
      (List.mergeSort_perm E.boundary (· ≤ ·)).mem_iff]
  refine ⟨?_, cell_eq hD hE hp hq
    ((range_sub hD hE hi hm).antisymm (range_sub hE hD hj fun v => (hm v).symm))⟩
  have h1 := h.1
  cases hd : D.blue <;> cases he : E.blue <;> simp [hd, he] at h1 ⊢
end disks

section callers
variable {k : ℕ} {x : FiniteSample k}

theorem exact_terminal {c d : FanCaller (ST1.representative x.1.1)} (hc : P872.Exact c.disk)
    (h : terminalCaller x c = some d) : P872.Exact d.disk := by
  unfold terminalCaller at h
  cases ht : c.target x with
  | none => simp [ht] at h
  | some t =>
    simp only [ht, bind, Option.bind] at h
    cases hl : (callerTrace x c).getLast? with
    | none =>
      simp only [hl, Option.map_none, Option.getD_none] at h
      split_ifs at h; cases h; exact hc
    | some a =>
      simp only [hl, Option.map_some, Option.getD_some] at h
      split_ifs at h; cases h
      exact (P872.exact_after hc (List.mem_of_getLast? hl)).2

theorem exact_child {c d : FanCaller (ST1.representative x.1.1)} (hc : P872.Exact c.disk)
    (h : d ∈ callerChildren x c) : P872.Exact d.disk := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map,
    Option.mem_toList] at h
  rcases h with ⟨a, ha, rfl⟩ | h
  · rw [P505.detachedCaller_disk]
    exact (P872.exact_after hc ha).1
  · exact exact_terminal hc h

theorem exact_descend (a : List ℕ) {c d : FanCaller (ST1.representative x.1.1)}
    (hc : P872.Exact c.disk) (h : descendCaller x c a = some d) : P872.Exact d.disk := by
  induction a generalizing c with
  | nil => cases h; exact hc
  | cons i a ih =>
    simp only [descendCaller, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, h⟩ := h
    exact ih (exact_child hc (List.mem_of_getElem? he)) h
end callers

theorem exact_caller {x : PalmSample} {a : S12.Address} {c} (h : finiteCaller x a = some c) :
    P872.Exact c.disk := by
  unfold finiteCaller at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨pair, hp, h⟩ := h
  obtain ⟨h1, h2⟩ := P872.exact_cut hp
  rcases a with _ | ⟨_ | i, a⟩
  · cases h; exact h1
  · exact exact_descend (x := x.2.1) a (c := freshCaller x.2.1 pair.2 true) h2 h
  · exact exact_descend (x := x.2.1) (i :: a) (c := freshCaller x.2.1 pair.1 true) h1 h

theorem birthKey_some {x : PalmSample} {i : ℕ} {c} (h : finiteCaller x (addressAt i) = some c) :
    birthKeyAt i x = Encodable.encode c.disk.key := by
  simp only [birthKeyAt, h, Option.map_some, Option.getD_some]

/-- The two key clauses hold at every sample. -/
theorem keys (x : PalmSample) (i j : ℕ) :
    (sameBirthAt x i j → birthKeyAt i x = birthKeyAt j x) ∧
    (conflictingAt x i j → birthKeyAt i x ≠ birthKeyAt j x) := by
  constructor
  · rintro ⟨c, d, hc, hd, hb, hr, hp, hq, -⟩
    rw [birthKey_some hc, birthKey_some hd,
      key_eq (exact_caller hc) (P505.finiteCaller_injective x _ hc) (exact_caller hd)
        (P505.finiteCaller_injective x _ hd) hp hq hb hr]
  · rintro ⟨⟨c, hc, -, hp⟩, ⟨d, hd, -, hq⟩, c', d', hc', hd', hne⟩ he
    cases hc.symm.trans hc'
    cases hd.symm.trans hd'
    rw [birthKey_some hc, birthKey_some hd, Encodable.encode_inj] at he
    obtain ⟨h1, h2⟩ := of_key (exact_caller hc) (P505.finiteCaller_injective x _ hc)
      (exact_caller hd) (P505.finiteCaller_injective x _ hd) hp hq he
    exact hne.elim (· h1) (· h2)

theorem Gap6_of : CriticalFK.P558.Gap6 := fun _ _ => ae_of_all _ keys

end CriticalFK.P947

#print axioms CriticalFK.P947.Gap6_of
