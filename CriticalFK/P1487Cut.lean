import CriticalFK.P1487Rim
import CriticalFK.P1284Final

/-! P1487: one drawn step takes the polygon apart; slots which are not consumed keep their edges. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1487
open I01 S03 ST1 P490 P506

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The polygon `T` is cut into the child `C`, the next polygon `E` and exposed flags. -/
structure Cut (T C E : EmbeddedDisk M) : Prop where
  pos : 0 < T.filling.1
  gT : DiskGeometry T
  gC : DiskGeometry C
  gE : DiskGeometry E
  subC : C.cell ⊆ T.cell
  subE : E.cell ⊆ T.cell
  disj : ∀ a b, C.dart a ≠ E.dart b
  slot : ∀ a b, T.dart a = E.dart b → Slot T.filling.2 a → Slot E.filling.2 b
  point : C.filling.1 = 0 → ∃ s, (∀ b, E.dart b ≠ s) ∧ C.point ∈ tutteSideTrace M s
  cover : ∀ a, (∃ c, C.dart c = T.dart a) ∨ (∃ c, E.dart c = T.dart a) ∨ (∃ t, T.dart a = .inl t) ∨
    tutteSideTrace M (T.dart a) = T.slotTrace 0

theorem reroot_dart {E₀ E : EmbeddedDisk M} {i : ℕ} (h : EmbeddedReroot E₀ E i) (h0 : E₀.filling.1 ≠ 0) :
    ∃ e : DiskDart E.filling.2 ≃ DiskDart E₀.filling.2, (∀ a, E.dart a = E₀.dart (e a)) ∧
      (∀ a, Slot E₀.filling.2 (e a) ↔ Slot E.filling.2 a) ∧
      ∀ m < E.filling.1, E.slotTrace m = E₀.slotTrace ((m + i) % E₀.filling.1) := by
  obtain ⟨e, he, hd⟩ := P1284.embedded_reroot_isReroot h h0
  refine ⟨e, hd, fun a => reroot_slot he, fun m hm => ?_⟩
  obtain ⟨a, ha⟩ := bd_exists E.filling.2 (by omega) m
  have h1 := he.2.2.2.2 m hm
  rw [ha] at h1
  rw [slotTrace_some ha, slotTrace_some h1.symm, hd]

theorem Cut.reroot {T C E₀ E : EmbeddedDisk M} {i : ℕ} (h : Cut T C E₀) (hr : EmbeddedReroot E₀ E i) : Cut T C E := by
  by_cases h0 : E₀.filling.1 = 0
  · have he := hr.2.2.2
    rw [ite_eq_left h0] at he
    subst he; exact h
  · obtain ⟨e, hd, hs, -⟩ := reroot_dart hr h0
    obtain ⟨h1, h2⟩ := P1284.reroot_inheritance n M E₀ E i hr h.gE
    refine ⟨h.pos, h.gT, h.gC, h1, h.subC, h2.trans h.subE, fun a b => by rw [hd]; exact h.disj a _,
      fun a b hab ha => (hs b).1 (h.slot a _ (hab.trans (hd b)) ha), fun hz => ?_, fun a => ?_⟩
    · obtain ⟨s, hs, hp⟩ := h.point hz
      exact ⟨s, fun b => by rw [hd]; exact hs _, hp⟩
    · rcases h.cover a with h1 | ⟨c, hc⟩ | h1
      · exact .inl h1
      · exact .inr (.inl ⟨e.symm c, by rw [hd, e.apply_symm_apply, hc]⟩)
      · exact .inr (.inr h1)

/-- What is not inside of `E` meets `E` on the rim. -/
theorem Cut.rim_next {T C E : EmbeddedDisk M} (h : Cut T C E) : rim T ∩ E.cell ⊆ rim E := by
  rintro x ⟨hx, hc⟩
  obtain ⟨i, hx⟩ := mem_iUnion.1 hx
  obtain ⟨a, ha⟩ := bd_exists T.filling.2 h.pos i
  rw [slotTrace_some ha] at hx
  exact rim_of_side h.gE (fun b hb => h.slot a b hb.symm ⟨i, ha⟩) ⟨hx, hc⟩

theorem Cut.rim_child {T C E : EmbeddedDisk M} (h : Cut T C E) : C.cell ∩ E.cell ⊆ rim E := by
  rintro x ⟨(hx | hx) | ⟨h0, rfl⟩, hc⟩
  · obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨a, ha⟩ := ((good h.gC).flags_iff u).1 hu
    exact rim_of_flag h.gE (fun ⟨b, hb⟩ => h.disj a b (ha.trans hb.symm)) ⟨hx, hc⟩
  · obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    exact rim_of_side h.gE (fun b hb => (h.disj a b hb.symm).elim) ⟨hx, hc⟩
  · obtain ⟨s, hs, hp⟩ := h.point h0
    exact rim_of_side h.gE (fun b hb => (hs b hb).elim) ⟨hp, hc⟩

/-- `P579.DrawnTrace.exposed` for one step. -/
def expo (T C E : EmbeddedDisk M) : Set (FlagSphere M.1.val) :=
  (⋃ t ∈ T.flags \ (C.flags ∪ E.flags), range (flagInclusion M.1.val t)) ∪ T.slotTrace 0 ∪ E.slotTrace 0

theorem Cut.rim_expo {T C E : EmbeddedDisk M} (h : Cut T C E) : expo T C E ∩ E.cell ⊆ rim E := by
  rintro x ⟨(hx | hx) | hx, hc⟩
  · obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
    exact rim_of_flag h.gE (fun hh => hu.2 (.inr (((good h.gE).flags_iff u).2 hh))) ⟨hx, hc⟩
  · exact h.rim_next ⟨mem_iUnion.2 ⟨0, hx⟩, hc⟩
  · exact mem_iUnion.2 ⟨0, hx⟩

theorem Cut.cells {T C E : EmbeddedDisk M} (h : Cut T C E) : T.cell = expo T C E ∪ C.cell ∪ E.cell := by
  have hf : ∀ {t x}, t ∈ T.flags → x ∈ range (flagInclusion M.1.val t) → x ∈ expo T C E ∪ C.cell ∪ E.cell := by
    intro t x ht hx
    by_cases h1 : t ∈ C.flags
    · exact .inl (.inr (flag_cell h1 hx))
    by_cases h2 : t ∈ E.flags
    · exact .inr (flag_cell h2 hx)
    · exact .inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨t, ⟨ht, fun hh => hh.elim h1 h2⟩, hx⟩))))
  refine Subset.antisymm ?_ (union_subset (union_subset ?_ h.subC) h.subE)
  · rintro x ((hx | hx) | ⟨h0, -⟩)
    · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
      exact hf ht hx
    · obtain ⟨a, hx⟩ := mem_iUnion.1 hx
      rcases h.cover a with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨t, ht⟩ | h1
      · exact .inl (.inr (trace_cell C c (hc ▸ hx)))
      · exact .inr (trace_cell E c (hc ▸ hx))
      · rw [ht] at hx
        obtain ⟨p, -, rfl⟩ := hx
        exact hf (((good h.gT).flags_iff t).2 ⟨a, ht⟩) ⟨p, rfl⟩
      · exact .inl (.inl (.inl (.inr (h1 ▸ hx))))
    · exact absurd h0 h.pos.ne'
  · refine union_subset (union_subset ?_ (slotTrace_cell T 0)) ((slotTrace_cell E 0).trans h.subE)
    exact iUnion₂_subset fun t ht => flag_cell ht.1

/-! ### Bridges -/

theorem sub_slot {T : S08.Filling} {Q : S48.Piece T} (h : Sub T Q) {b} (hb : Slot T.2 (Q.dart b)) : Slot Q.filling.2 b := by
  by_contra hn; exact (h.next b hn).2 hb

theorem bridge_per {p q : ℕ} {A : Disk p} {B : Disk q} {T : S08.Filling} {e : BridgeDart A B ≃ DiskDart T.2}
    (h : BJoin A B T e) : p + q + 2 = T.1 := by
  have hp : 0 < T.1 := pos_of_dart (e (.inr false))
  have h0 := h.2.2.2 0 hp
  have hit : ∀ i, boundaryDart T.2 i = some (e ((bridgeNext A B)^[i] (.inr false))) := by
    intro i
    have hn : Function.Semiconj e (bridgeNext A B) (diskNext T.2) := h.2.1
    rw [(hn.iterate_right i).eq]
    have h1 := P487.bd_iter T.2 h0 i
    rwa [Nat.zero_add] at h1
  have hlast : (bridgeNext A B)^[p + q + 2] (.inr false) = .inr false := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [show p + 0 + 2 = (p + 1) + 1 by omega, Function.iterate_succ_apply', iter_mid]
      cases B with
      | inl u => rfl
      | inr U => exact absurd U.2.property.1 (by omega)
    · obtain ⟨b, hb⟩ := bd_exists B hq (q - 1)
      rw [show p + q + 2 = (p + 2 + (q - 1)) + 1 by omega, Function.iterate_succ_apply', iter_right (by omega) hb,
        next_right, ite_eq_left hb]
  have h1 : T.1 ≤ p + q + 2 := by
    by_contra hlt
    have := bd_inj T.2 (i := p + q + 2) (j := 0) (by omega) hp (by rw [hit, hlast, h0]; rfl)
    omega
  have h2 : (bridgeNext A B)^[T.1] (.inr false) = .inr false := by
    have h3 := P160.boundary_period T.2 0
    rw [Nat.zero_add, hit, h0] at h3
    exact e.injective (Option.some.inj h3)
  by_contra hne
  have hlt : T.1 < p + q + 2 := by omega
  rcases Nat.lt_or_ge T.1 (p + 1) with h3 | h3
  · obtain ⟨a, ha⟩ := bd_exists A (by omega) (T.1 - 1)
    have := iter_left (B := B) (by omega) ha
    rw [show T.1 - 1 + 1 = T.1 by omega, h2] at this
    cases this
  rcases Nat.lt_or_ge T.1 (p + 2) with h4 | h4
  · rw [show T.1 = p + 1 by omega, iter_mid] at h2
    cases h2
  · obtain ⟨a, ha⟩ := bd_exists B (by omega) (T.1 - (p + 2))
    have := iter_right (A := A) (by omega) ha
    rw [show p + 2 + (T.1 - (p + 2)) = T.1 by omega, h2] at this
    cases this

theorem root_zero {T : EmbeddedDisk M} {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : α ≃ DiskDart T.filling.2} (h : S48.IsJoin T.filling flip next crossed root e) :
    T.slotTrace 0 = tutteSideTrace M (T.dart (e root)) :=
  slotTrace_some (h.2.2.2 0 (pos_of_dart (e root)))

theorem bridge_cut {T D E : EmbeddedDisk M} (hT : DiskGeometry T) (h : EmbeddedBridge T.rootState D E) :
    D.filling.1 + E.filling.1 + 2 = T.filling.1 ∧ Cut T D E ∧ Cut T E D ∧
    (∀ m < E.filling.1, E.slotTrace m = T.slotTrace (D.filling.1 + 2 + m)) ∧
    ∀ m < D.filling.1, D.slotTrace m = T.slotTrace (m + 1) := by
  have h' := h
  obtain ⟨(e : BridgeDart D.filling.2 E.filling.2 ≃ DiskDart T.filling.2), hj,
    (hd : ∀ a, D.dart a = T.dart (e (.inl (.inl a)))), (he : ∀ a, E.dart a = T.dart (e (.inl (.inr a)))), -, -,
    (hdp : _ → D.point = sideOrigin M (T.dart (e (.inr true)))),
    (hep : _ → E.point = sideOrigin M (T.dart (e (.inr false))))⟩ := h
  have hj' := P1284.active_join hT.injective hj
  have hper := bridge_per hj'
  obtain ⟨gD, gE, sD, sE⟩ := P1284.bridge_inheritance n M T D E hper hT h'
  have hsd := bridge_sub_left hj' hper
  have hse := bridge_sub_right hj' hper
  have hne : ∀ {x y}, T.dart (e x) = T.dart (e y) → x = y := fun h => e.injective (hT.injective h)
  have hr : ∀ b, tutteSideTrace M (T.dart (e (.inr b))) = T.slotTrace 0 := by
    intro b
    cases b
    · exact (root_zero hj').symm
    · have h1 : e (.inr true) = diskFlip T.filling.2 (e (.inr false)) := hj'.1 (.inr false)
      rw [h1, hT.flip, trace_flip]; exact (root_zero hj').symm
  refine ⟨hper, ⟨by omega, hT, gD, gE, sD, sE, ?_, ?_, ?_, ?_⟩, ⟨by omega, hT, gE, gD, sE, sD, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b hab; rw [hd, he] at hab; cases hne hab
  · intro a b hab ha; rw [he] at hab; rw [hT.injective hab] at ha; exact sub_slot hse ha
  · intro hz
    refine ⟨T.dart (e (.inr true)), fun b hb => ?_, ?_⟩
    · rw [he] at hb; cases hne hb
    · rw [hdp hz]; exact P506.sideOrigin_mem_trace M _
  · intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with (c | c) | b
    · exact .inl ⟨c, hd c⟩
    · exact .inr (.inl ⟨c, he c⟩)
    · exact .inr (.inr (.inr (hr b)))
  · intro a b hab; rw [hd, he] at hab; cases hne hab
  · intro a b hab ha; rw [hd] at hab; rw [hT.injective hab] at ha; exact sub_slot hsd ha
  · intro hz
    refine ⟨T.dart (e (.inr false)), fun b hb => ?_, ?_⟩
    · rw [hd] at hb; cases hne hb
    · rw [hep hz]; exact P506.sideOrigin_mem_trace M _
  · intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with (c | c) | b
    · exact .inr (.inl ⟨c, hd c⟩)
    · exact .inl ⟨c, he c⟩
    · exact .inr (.inr (.inr (hr b)))
  · intro m hm
    obtain ⟨a, ha⟩ := bd_exists E.filling.2 (by omega) m
    have h1 := hj'.2.2.2 (D.filling.1 + 2 + m) (by omega)
    rw [iter_right hm ha] at h1
    rw [slotTrace_some ha, slotTrace_some h1, he]
  · intro m hm
    obtain ⟨a, ha⟩ := bd_exists D.filling.2 (by omega) m
    have h1 := hj'.2.2.2 (m + 1) (by omega)
    rw [iter_left hm ha] at h1
    rw [slotTrace_some ha, slotTrace_some h1, hd]

/-! ### Rings -/

theorem face_cut {T D E : EmbeddedDisk M} {s : F14.Side} {runs : List ℕ} (hT : DiskGeometry T)
    (h : EmbeddedFaceModel T D E s runs) : Cut T D E ∧
    ∀ m, m + 1 < T.filling.1 → T.slotTrace (m + 1) = E.slotTrace (runs.length - 1 + m) := by
  have h' := h
  obtain ⟨hk, hsum, hper, e, hj, hd, he, -, -, hep, i, t, ht, hdp⟩ := h
  have hj' := P1284.active_join hT.injective hj
  obtain ⟨gD, gE, sD, sE⟩ := P1284.face_inheritance_plan P1328.Gap1_of P1329.Gap2_of n M T D E s runs hT h'
  obtain ⟨hsd, hse⟩ := P1284.face_sub_run hk hsum hper hj'
  have hne : ∀ {x y}, T.dart (e x) = T.dart (e y) → x = y := fun h => e.injective (hT.injective h)
  have hr : ∀ b, tutteSideTrace M (T.dart (e (.inl (.inr b)))) = T.slotTrace 0 := by
    intro b
    cases b
    · exact (root_zero hj').symm
    · have h1 : e (.inl (.inr true)) = diskFlip T.filling.2 (e (.inl (.inr false))) := hj'.1 (.inl (.inr false))
      rw [h1, hT.flip, trace_flip]; exact (root_zero hj').symm
  refine ⟨⟨pos_of_dart (e (.inl (.inr false))), hT, gD, gE, sD, sE, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b hab; rw [hd, he] at hab; cases hne hab
  · intro a b hab ha; rw [he] at hab; rw [hT.injective hab] at ha; exact sub_slot hse ha
  · intro hz
    have key : ∃ s : TutteSide M, (∀ b, E.dart b ≠ s) ∧
        flagInclusion M.1.val t (triangleCorner (if D.blue then 0 else 2)) ∈ tutteSideTrace M s := by
      refine ⟨.inl t, fun b hb => ?_, ?_⟩
      · rw [he, ← ht] at hb; cases hne hb
      · refine ⟨_, ?_, rfl⟩
        cases D.blue <;> simp [barycentric, triangleCorner]
    rw [hdp hz]; exact key
  · intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with ((c | c) | b) | y
    · exact .inl ⟨c, hd c⟩
    · exact .inr (.inl ⟨c, he c⟩)
    · exact .inr (.inr (.inr (hr b)))
    · exact .inr (.inr (.inl ((hT.crossed _).1 ((hj'.2.2.1 (.inr y)).1 trivial))))
  · intro m hm
    have H := run_RW D.filling.2 E.filling.2 s hk hsum.symm (by omega)
    obtain ⟨a, ha⟩ := bd_exists E.filling.2 (by omega) (runs.length - 1 + m)
    have h1 := hj'.2.2.2 (m + 1) hm
    rw [H.iter (by rw [run_true]; omega) (by rw [run_true]; exact ha)] at h1
    rw [slotTrace_some ha, slotTrace_some h1, he]

end CriticalFK.P1487
