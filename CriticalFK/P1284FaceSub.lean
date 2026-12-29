import CriticalFK.P1284Transfer

/-! Subdisks and physical containment for rings, including a monogon parent. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1284
open I01 S03 S08 P490 P506

variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool}
  {T : Filling} {e : FaceDart D E w.length ≃ DiskDart T.2}

theorem monogon_slot (h : FJoin D E w T e) (hp : T.1 = 1)
    {x : FaceDart D E w.length} (hx : Slot T.2 (e x)) : x = .inl (.inr false) := by
  obtain ⟨m, hm, hx⟩ := hx.lt
  obtain rfl : m = 0 := by omega
  rw [h.2.2.2 0 hm] at hx
  exact (e.injective (Option.some.inj hx)).symm

theorem face_sub_inner_one (h : FJoin D E w T e) (hp : T.1 = 1) :
    Sub T ⟨⟨k, D⟩, fun a => e (.inl (.inl (.inl a)))⟩ where
  inj _ _ h1 := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (e.injective h1)))
  flip a := h.1 (.inl (.inl (.inl a)))
  cross a := h.2.2.1 (.inl (.inl (.inl a)))
  next a ha := by
    refine ⟨?_, fun hx => ?_⟩
    · rw [← h.2.1, next_nobase]
      rintro ⟨i, hi⟩
      rcases base_cases i _ hi with ⟨_, _, hh⟩ | ⟨_, _, b, _, hh⟩ | ⟨_, b, hb, hh⟩ <;> cases hh
      exact ha hb
    · cases monogon_slot h hp hx

theorem face_sub_outer_one (h : FJoin D E w T e) (hp : T.1 = 1) :
    Sub T ⟨⟨q, E⟩, fun a => e (.inl (.inl (.inr a)))⟩ where
  inj _ _ h1 := Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (e.injective h1)))
  flip a := h.1 (.inl (.inl (.inr a)))
  cross a := h.2.2.1 (.inl (.inl (.inr a)))
  next a ha := by
    refine ⟨?_, fun hx => ?_⟩
    · have hb : ¬ ∃ i, faceBase D E w i = some (.inl (.inl (.inr a))) := by
        rintro ⟨i, hi⟩
        rcases base_cases i _ hi with ⟨_, _, hh⟩ | ⟨_, _, b, hb, hh⟩ | ⟨_, b, _, hh⟩ <;> cases hh
        exact ha ⟨_, hb⟩
      rw [← h.2.1, next_nobase hb]
      change e (.inl (.inl (.inr (diskNext E a)))) =
        e (if boundaryDart E (q-1) = some a then .inl (.inr false)
          else .inl (.inl (.inr (diskNext E a))))
      rw [ite_eq_right (show boundaryDart E (q-1) ≠ some a from fun hh => ha ⟨_, hh⟩)]
    · cases monogon_slot h hp hx

theorem face_sub_run {side : F14.Side} {runs : List ℕ}
    (hk : 0 < runs.length) (hs : runs.sum = k)
    (hp : q + 2 = T.1 + runs.length)
    {e : FaceDart D E (runWord side runs).length ≃ DiskDart T.2}
    (h : FJoin D E (runWord side runs) T e) :
    Sub T ⟨⟨k, D⟩, fun a => e (.inl (.inl (.inl a)))⟩ ∧
    Sub T ⟨⟨q, E⟩, fun a => e (.inl (.inl (.inr a)))⟩ := by
  have ht := pos_of_dart (e (.inl (.inr false)))
  by_cases h1 : T.1 = 1
  · exact ⟨face_sub_inner_one h h1, face_sub_outer_one h h1⟩
  · have H := run_RW D E side hk hs.symm (by omega)
    have hp' : q + 2 = T.1 + ct (runWord side runs) true (runWord side runs).length := by
      rwa [run_true]
    exact ⟨face_sub_inner H h hp', face_sub_outer H h hp'⟩

variable {n : ℕ+} {M : ST1.Decorated n}

theorem flag_mem_cell {T : EmbeddedDisk M} (h : DiskGeometry T)
    {a : DiskDart T.filling.2} {t : ST1.Flag n} (ha : T.dart a = .inl t)
    (z : ST1.Triangle) : ST1.flagInclusion M.1.val t z ∈ T.cell := by
  apply Or.inl; apply Or.inl
  apply mem_iUnion₂.mpr
  refine ⟨t, ?_, ⟨z, rfl⟩⟩
  refine ⟨a, (not_slot_iff _).1 ?_, t, ha, rfl⟩
  intro hs
  exact hs.uncrossed ((h.crossed a).2 ⟨t, ha⟩)

theorem face_containment {T D E : EmbeddedDisk M} {s : F14.Side} {runs : List ℕ}
    (hT : DiskGeometry T) (h : EmbeddedFaceModel T D E s runs) :
    D.cell ⊆ T.cell ∧ E.cell ⊆ T.cell := by
  obtain ⟨hk, hsum, hper, e, hj, hd, he, _, _, hep, i, t, ht, hdp⟩ := h
  have hj' := active_join hT.injective hj
  obtain ⟨hsd, hse⟩ := face_sub_run hk hsum hper hj'
  constructor
  · apply cell_of_sub _ hsd hd
    intro hz
    rw [hdp hz]
    exact flag_mem_cell hT ht _
  · apply cell_of_sub _ hse he
    intro hz
    rw [hep hz]
    exact origin_mem_cell T _

#print axioms face_containment
end CriticalFK.P1284
