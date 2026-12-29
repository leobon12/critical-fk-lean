import CriticalFK.P1579
import CriticalFK.P1665Kids
import CriticalFK.P1471Rope

/-! P2079, part 1: finite facts. The place of an element in a list sorted by size (`sorted_pick`); the disks of one route are apart, so an operation is found from the caller which it detaches;
the children of the entry of a terminal are the later children of its caller (`entry_children`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2079
open I01 S03 S08 S48 P656 P1291

/-- **Place in a sorted list.** The elements of L which are at least as large as `w i₀` are the `w i`, i in F, of different sizes. -/
theorem sorted_pick {α ι : Type*} (κ : α → ℕ) (L : List α) (F : Finset ι) (w : ι → α) {i₀ : ι} (hi : i₀ ∈ F) (h1 : ∀ i ∈ F, κ (w i₀) ≤ κ (w i) → w i ∈ L)
    (h2 : ∀ y ∈ L, κ (w i₀) ≤ κ y → ∃ i ∈ F, w i = y) (h3 : ∀ i ∈ F, ∀ i' ∈ F, κ (w i) = κ (w i') → i = i') (h4 : (L.filter fun y => decide (κ (w i₀) ≤ κ y)).Nodup) :
    (L.mergeSort fun a b => decide (κ a ≥ κ b))[(F.filter fun i => κ (w i₀) < κ (w i)).card]? = some (w i₀) := by
  set S := L.mergeSort fun a b => decide (κ a ≥ κ b) with hS
  have hp : S.Pairwise fun a b => decide (κ a ≥ κ b) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hperm : S.Perm L := List.mergeSort_perm _ _
  obtain ⟨q, hq, hq'⟩ := List.getElem_of_mem (hperm.mem_iff.2 (h1 i₀ hi le_rfl))
  have hsplit : S = S.take q ++ w i₀ :: S.drop (q + 1) := by
    rw [← hq', List.cons_getElem_drop_succ, List.take_append_drop]
  have hnd : (S.filter fun y => decide (κ (w i₀) ≤ κ y)).Nodup := (hperm.filter _).nodup_iff.2 h4
  have hbig : ∀ y ∈ S.take q, κ (w i₀) < κ y := by
    intro y hy
    rw [hsplit, List.pairwise_append] at hp
    have h5 : κ (w i₀) ≤ κ y := of_decide_eq_true (hp.2.2 y hy _ List.mem_cons_self)
    refine h5.lt_of_ne fun he => ?_
    obtain ⟨i, hi', rfl⟩ := h2 y (hperm.mem_iff.1 (List.mem_of_mem_take hy)) h5
    obtain rfl := h3 _ hi _ hi' he
    rw [hsplit, List.filter_append, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_filter.2 ⟨hy, by simp⟩) _ (List.mem_filter.2 ⟨List.mem_cons_self, by simp⟩) rfl
  have hsmall : ∀ y ∈ w i₀ :: S.drop (q + 1), ¬ κ (w i₀) < κ y := by
    intro y hy
    rw [hsplit, List.pairwise_append, List.pairwise_cons] at hp
    rcases List.mem_cons.1 hy with rfl | hy
    · exact lt_irrefl _
    · exact not_lt.2 (of_decide_eq_true (hp.2.1.1 y hy))
  have hc : (S.filter fun y => decide (κ (w i₀) < κ y)) = S.take q := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_eq_self.2 fun y hy => decide_eq_true (hbig y hy),
      List.filter_eq_nil_iff.2 fun y hy h => hsmall y hy (of_decide_eq_true h), List.append_nil]
  have hq2 : (F.filter fun i => κ (w i₀) < κ (w i)).card = q := by
    have hnd' : (S.take q).Nodup := by
      rw [← hc]
      refine hnd.sublist ?_
      have e : (S.filter fun y => decide (κ (w i₀) < κ y)) = (S.filter fun y => decide (κ (w i₀) ≤ κ y)).filter fun y => decide (κ (w i₀) < κ y) := by
        rw [List.filter_filter]
        refine List.filter_congr fun y _ => ?_
        by_cases h : κ (w i₀) < κ y <;> simp [h, le_of_lt]
      rw [e]; exact List.filter_sublist
    have e : (S.take q).toFinset = (F.filter fun i => κ (w i₀) < κ (w i)).image w := by
      ext y
      rw [List.mem_toFinset, Finset.mem_image]
      constructor
      · intro hy
        obtain ⟨i, hi', rfl⟩ := h2 y (hperm.mem_iff.1 (List.mem_of_mem_take hy)) (hbig y hy).le
        exact ⟨i, Finset.mem_filter.2 ⟨hi', hbig _ hy⟩, rfl⟩
      · rintro ⟨i, hi', rfl⟩
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hi'
        rw [← hc]
        exact List.mem_filter.2 ⟨hperm.mem_iff.2 (h1 i h5 h6.le), decide_eq_true h6⟩
    have h7 := List.toFinset_card_of_nodup hnd'
    rw [e, Finset.card_image_of_injOn fun i hi' i' hi'' h => h3 i (Finset.mem_filter.1 hi').1 i' (Finset.mem_filter.1 hi'').1 (congrArg κ h), List.length_take] at h7
    omega
  rw [hq2, List.getElem?_eq_getElem hq, hq']

section route
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

/-- The children of a caller in the order of the route, the survivor last. -/
def route (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (l : ℕ) : List (FanCaller (ST1.representative x.1.1)) :=
  ((callerTrace x c).drop l).map (detachedCaller x c) ++ (terminalCaller x c).toList

theorem route_apart (l : ℕ) : (route x c l).Pairwise P913.Apart := by
  have h : (callerChildren x c).Perm (route x c 0) := List.mergeSort_perm _ _
  have h0 : (route x c 0).Pairwise P913.Apart :=
    (h.pairwise_iff fun {a b} (h : P913.Apart a b) => Disjoint.symm h).1 (P913.children_split c).1
  refine h0.sublist ?_
  unfold route
  rw [List.drop_zero]
  exact ((List.drop_sublist _ _).map _).append (List.Sublist.refl _)

theorem apart_ne {d e : FanCaller (ST1.representative x.1.1)} (h : P913.Apart d e) (hd : 0 < d.disk.filling.1) : d ≠ e := by
  rintro rfl
  exact P874.key_ne_of_disjoint hd h rfl

/-- Large members of a route are different. -/
theorem route_nodup (l : ℕ) {r : ℕ} (hr : 0 < r) : ((route x c l).filter fun d => decide (r ≤ d.disk.filling.1)).Nodup := by
  have h1 := (route_apart (x := x) (c := c) l).sublist (List.filter_sublist (p := fun d => decide (r ≤ d.disk.filling.1)))
  refine h1.imp_of_mem fun {d e} hd _ h => apart_ne h ?_
  exact hr.trans_le (of_decide_eq_true (List.mem_filter.1 hd).2)

/-- An operation is known from the caller which it detaches. -/
theorem event_unique {I I' : ℕ} {e e'} (h : (callerTrace x c)[I]? = some e) (h' : (callerTrace x c)[I']? = some e') (he : detachedCaller x c e = detachedCaller x c e')
    (hp : 0 < e.child.filling.1) : I = I' := by
  have key : ∀ {I I' : ℕ} {e e'}, (callerTrace x c)[I]? = some e → (callerTrace x c)[I']? = some e' → detachedCaller x c e = detachedCaller x c e' →
      0 < e.child.filling.1 → ¬ I < I' := by
    intro I I' e e' h h' he hp hlt
    have h0 := (List.pairwise_append.1 (route_apart (x := x) (c := c) 0)).1
    rw [List.drop_zero] at h0
    obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨g3, g4⟩ := List.getElem?_eq_some_iff.1 h'
    have := List.pairwise_iff_getElem.1 h0 I I' (by simpa using g1) (by simpa using g3) hlt
    rw [List.getElem_map, List.getElem_map, g2, g4] at this
    exact apart_ne this (by rwa [P505.detachedCaller_disk]) he
  have hp' : 0 < e'.child.filling.1 := by
    have := congrArg (fun d : FanCaller _ => d.disk.filling.1) he
    simp only [P505.detachedCaller_disk] at this
    omega
  have := key h h' he hp
  have := key h' h he.symm hp'
  omega

/-- The survivor is not detached by an operation. -/
theorem terminal_ne {I : ℕ} {e d} (h : (callerTrace x c)[I]? = some e) (hd : terminalCaller x c = some d) (hp : 0 < e.child.filling.1) : detachedCaller x c e ≠ d := by
  have h0 := (List.pairwise_append.1 (route_apart (x := x) (c := c) 0)).2.2
  rw [List.drop_zero] at h0
  exact apart_ne (h0 _ (List.mem_map_of_mem (List.mem_of_getElem? h)) d (by rw [hd]; simp)) (by rwa [P505.detachedCaller_disk])

/-- **The children of a stopped caller** are the later children of the caller. -/
theorem stopped_route (hc : CallerValid c) {l : ℕ} {z : PeelState (ST1.representative x.1.1)} (hz : P872.before (P872.start x c) (callerTrace x c) l = some z)
    (hl : l < (callerTrace x c).length) : callerChildren x (stopped c z) = (route x c l).mergeSort fun a b => decide (a.disk.filling.1 ≥ b.disk.filling.1) := by
  obtain ⟨t, ht⟩ : ∃ t, c.target x = some t := by
    cases h : c.target x with
    | some t => exact ⟨t, rfl⟩
    | none => simp [callerTrace, h] at hl
  have hk : P1232.Keep c.disk.boundary z.pointedDisk (stopped c z).disk :=
    ⟨P1579.pointed_old (P1579.state_active hc hz) (P1579.state_data hc hz).1, fun _ _ h => h⟩
  have h1 := P1665.terminal_same hc hz (P1579.stopped_keeps hc hz ht) hl fun e he u hu hb => (P1232.keep_caller hk he).2.2 u (hc.2.1 u hu) hb
  unfold callerChildren route
  rw [h1, P1579.stopped_tail hc hz]
  congr 2
  refine List.map_congr_left fun e he => P1579.stopped_detached hc hz ?_
  rwa [P1579.stopped_tail hc hz]
end route

/-- **The entry of a terminal**: its cell is the remaining disk, its children are the later children of the caller. -/
theorem entry_children {x : PalmSample} (hx : x.2.2.2 = false) {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i l : ℕ} {n a t} {c D}
    (hd : terminalEntry x (readMosaicPiece x P q m i (.terminal n t)) = some D) (hs : mosaicCaller x n = finiteCaller x a) (hc : finiteCaller x a = some c)
    (hl : requestStep x P q m n t = l) (hlt : l < (callerTrace x.2.1 c).length) :
    (∃ z, requestState x a l = some z ∧ D.disk.cell = z.disk.cell) ∧ callerChildren x.2.1 D = (route x.2.1 c l).mergeSort fun a b => decide (a.disk.filling.1 ≥ b.disk.filling.1) := by
  obtain ⟨c', z, h1, h2, h3⟩ := P1665.entry_cases hd
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans (hs.symm.trans h1))
  rw [hl] at h2 h3
  have h2' : requestState x a l = some z := by rw [← P873.state_same hs]; exact h2
  have hz : P872.before (P872.start x.2.1 c) (callerTrace x.2.1 c) l = some z := by
    rw [P874.requestState_eq h1, P874.requestTrace_eq h1] at h2; exact h2
  rcases h3 with ⟨rfl, rfl⟩ | rfl
  · refine ⟨⟨z, h2', ?_⟩, by unfold route callerChildren; rw [List.drop_zero]⟩
    rw [P874.requestState_zero h1] at h2
    cases h2; rfl
  · refine ⟨⟨z, h2', ?_⟩, stopped_route (x := x.2.1) (P1291.mosaic_good hx h1).1 hz hlt⟩
    have he := (P872.request_step h2' (e := (callerTrace x.2.1 c)[l]) (by simp [requestTrace, hc, hlt])).2
    exact (P1471.reroot_same z.disk he _).2

end CriticalFK.P2079
