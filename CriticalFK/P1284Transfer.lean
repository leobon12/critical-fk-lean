import CriticalFK.P1284Outline
import CriticalFK.P656PlacedJoin

noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1284
open I01 S03 S08 P490 P506
variable {n : ℕ+} {M : ST1.Decorated n}

theorem not_slot_iff {p : ℕ} {D : Disk p} (a : DiskDart D) :
    (¬ Slot D a) ↔ ∀ i < p, boundaryDart D i ≠ some a := by
  constructor
  · exact fun h i _ hi => h ⟨i, hi⟩
  · intro h hs
    obtain ⟨i, hi, he⟩ := hs.lt
    exact h i hi he

theorem geometry_rim {T : EmbeddedDisk M} (h : DiskGeometry T)
    {a : DiskDart T.filling.2} (ha : Slot T.filling.2 a) :
    P70.sideColor M (T.dart a) = T.blue := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨q, hq, hb⟩ := h.colour i a hi
  simp [hq, P70.sideColor, hb]

theorem geometry_placed {T : EmbeddedDisk M} (h : DiskGeometry T) : P656.Placed T := by
  refine ⟨h.flip, h.crossed, h.turn, ?_, fun _ ha => geometry_rim h ha⟩
  intro a
  by_cases ha : Slot T.filling.2 (diskFlip _ a)
  · have hn := geometry_rim h ha.next
    have hf := geometry_rim h ha
    rw [h.flip] at hf
    have he : P70.sideColor M (T.dart a) = P70.sideColor M (tutteFlip M (T.dart a)) := by
      apply not_ne_iff.mp
      intro hc
      exact ha.uncrossed ((flip_crossed _ _).2 ((h.crossed a).2
        ((P70.sideColor_flip M _).1 hc)))
    exact hn.trans (he.trans hf).symm
  · dsimp only
    rw [h.next _ ((not_slot_iff _).1 ha), h.flip]
    exact P656.color_turn _

theorem geometry_of_sub {T D : EmbeddedDisk M}
    (hT : DiskGeometry T) (f : DiskDart D.filling.2 → DiskDart T.filling.2)
    (hf : Sub T.filling ⟨D.filling, f⟩) (hd : ∀ a, D.dart a = T.dart (f a))
    (ht : Turn D.filling (fun a => sideOrigin M (D.dart a)))
    (hc : ∀ a, Slot D.filling.2 a → P70.sideColor M (D.dart a) = D.blue) :
    DiskGeometry D := by
  refine ⟨?_, ?_, ?_, ?_, ht, ?_⟩
  · intro a b hab
    apply hf.inj
    apply hT.injective
    simpa only [← hd] using hab
  · intro a
    simp only [hd]
    exact (congrArg T.dart (hf.flip a)).trans (hT.flip _)
  · intro a ha
    have hn := hf.next a ((not_slot_iff a).2 ha)
    simp only [hd]
    exact (congrArg T.dart hn.1).trans (hT.next _ ((not_slot_iff _).1 hn.2))
  · intro a
    rw [hf.cross, hT.crossed]
    simp only [hd]
  · intro i a ha
    have hs : Slot D.filling.2 a := ⟨i, ha⟩
    have hn : ¬ ∃ t, D.dart a = .inl t := by
      rw [hd, ← hT.crossed, ← hf.cross]
      exact hs.uncrossed
    cases he : D.dart a with
    | inl t => exact (hn ⟨t, he⟩).elim
    | inr q =>
      refine ⟨q, rfl, ?_⟩
      have hh := hc a hs
      rw [he] at hh
      change (!(triangleFlag M q).2) = D.blue at hh
      simpa only [Bool.not_not] using congrArg Bool.not hh

theorem cell_of_sub {T D : EmbeddedDisk M}
    (f : DiskDart D.filling.2 → DiskDart T.filling.2)
    (hf : Sub T.filling ⟨D.filling, f⟩) (hd : ∀ a, D.dart a = T.dart (f a))
    (hp : D.filling.1 = 0 → D.point ∈ T.cell) : D.cell ⊆ T.cell := by
  rintro x ((hx | hx) | ⟨hz, rfl⟩)
  · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨a, ha, u, hu, hut⟩ := ht
    apply Or.inl; apply Or.inl
    apply mem_iUnion₂.mpr
    refine ⟨t, ?_, hx⟩
    refine ⟨f a, (not_slot_iff _).1 (hf.next a ((not_slot_iff _).2 ha)).2, u, ?_, hut⟩
    exact (hd a).symm.trans hu
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    apply Or.inl; apply Or.inr
    exact mem_iUnion.mpr ⟨f a, by simpa only [hd] using ha⟩
  · exact hp hz

theorem origin_mem_cell (T : EmbeddedDisk M) (a : DiskDart T.filling.2) :
    sideOrigin M (T.dart a) ∈ T.cell :=
  Or.inl (Or.inr (mem_iUnion.mpr ⟨a, P506.sideOrigin_mem_trace M (T.dart a)⟩))

theorem active_join {T : EmbeddedDisk M} {α : Type}
    {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart T.filling.2} (hT : Function.Injective T.dart)
    (h : ActiveModel T.rootState flip next crossed root e) :
    S48.IsJoin T.filling flip next crossed root e := by
  have hp := pos_of_dart (e root)
  obtain ⟨a, ha⟩ := bd_exists T.filling.2 hp 0
  have hb := P656.boundary_get_eq T hp ha
  have he : e root = a := by
    apply hT
    apply P656.sideNumber_injective
    have hh := h.2.2.2
    change sideNumber (T.dart (e root)) = T.boundary[0]?.getD 0 at hh
    simpa only [hb, Option.getD_some] using hh
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro i _
  have hn : Function.Semiconj e next (diskNext T.filling.2) := h.2.1
  rw [(hn.iterate_right i).eq, he]
  simpa only [Nat.zero_add] using P487.bd_iter T.filling.2 ha i

theorem embedded_reroot_isReroot {D E : EmbeddedDisk M} {i : ℕ}
    (h : EmbeddedReroot D E i) (hp : D.filling.1 ≠ 0) :
    ∃ e : DiskDart E.filling.2 ≃ DiskDart D.filling.2,
      S48.IsReroot E.filling D.filling i e ∧ ∀ a, E.dart a = D.dart (e a) := by
  obtain ⟨hper, _, _, h⟩ := h
  rw [ite_eq_right hp] at h
  obtain ⟨r, e, hr, he, hf, hn, hc, hd⟩ := h
  refine ⟨e, ⟨hper, hf, hn, hc, ?_⟩, hd⟩
  intro m _
  obtain ⟨a, ha, hroot⟩ := Option.map_eq_some_iff.mp he
  have hs : Function.Semiconj e (diskNext E.filling.2) (diskNext D.filling.2) := hn
  have hem := P487.bd_iter E.filling.2 ha m
  rw [Nat.zero_add] at hem
  rw [hem, Option.map_some, (hs.iterate_right m).eq, hroot, P160.boundary_mod]
  simpa only [Nat.add_comm] using (P487.bd_iter D.filling.2 hr m).symm

theorem reroot_inheritance : RerootInheritance := by
  intro n M D E i hr hD
  by_cases hp : D.filling.1 = 0
  · have he := hr.2.2.2
    rw [ite_eq_left hp] at he
    subst E
    exact ⟨hD, Subset.rfl⟩
  · obtain ⟨e, he, hd⟩ := embedded_reroot_isReroot hr hp
    have hs := (Sub.whole D.filling).reroot he
    change Sub D.filling ⟨E.filling, fun a => e a⟩ at hs
    refine ⟨geometry_of_sub hD e hs hd ?_ ?_, cell_of_sub e hs hd ?_⟩
    · intro a
      simp only [hd, he.2.2.1, he.2.1]
      exact hD.turn _
    · intro a ha
      rw [hd, hr.2.2.1]
      exact geometry_rim hD ((reroot_slot he).2 ha)
    · intro hz
      exact (hp (hr.1 ▸ hz)).elim

#print axioms reroot_inheritance
end CriticalFK.P1284
