import CriticalFK.P2018Fol

/-! P2018. The rim of a caller against the boundaries of the states of a caller above it: few breaks, always in the same order. One chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2018
open I01 S08 S03 P799 P965 P872 P865 P1514 P1893
open P873 (child nameDarts)
open P1302 (callers readsTarget)
open P1751 (requests)
open P1647 (old_state old_mem slot_of mosaic_valid valid_state)
open P1981 (caller trace_pos kid_reads kid_mem)

variable {ch : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n a : S12.Address} {l l' : ℕ}

/-- Two states of one caller. -/
theorem run_fol {c} (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) (hl : l ≤ l') {z w} (hz : mosaicState x n l = some z)
    (hw : mosaicState x n l' = some w) : Fol 7 w.disk.boundary (Link z.disk.boundary) := by
  have vz := valid_state hc h0 hz
  have vw := valid_state hc h0 hw
  obtain ⟨W, h1, h2⟩ := state_nb vw
  refine ⟨W ++ [z.disk.boundary[z.disk.boundary.length - 1]?.getD 0, w.frame.left[low x n l l' .left]?.getD 0,
    w.frame.right[low x n l l' .right - 1]?.getD 0], by rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega, fun v v' a b => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at b
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨h, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩ := h2 v v' a b1
  · obtain ⟨p1, p2⟩ := P1649.side_old hc h0 hl hz hw (s := .left) k1
    obtain ⟨q1, q2⟩ := P1649.side_old hc h0 hl hz hw (s := .left) k2
    by_cases h3 : h + 1 < low x n l l' .left
    · exact .inr (nb_adj vz ⟨h, .inl ⟨p2 h3, q2 (by omega)⟩⟩ b2)
    · have h4 : h + 1 ≠ low x n l l' .left := fun e => b3 (by rw [← e, k1]; rfl)
      exact .inl ⟨by rw [p1]; exact h3, by rw [q1]; omega⟩
  · obtain ⟨p1, p2⟩ := P1649.side_old hc h0 hl hz hw (s := .right) k1
    obtain ⟨q1, q2⟩ := P1649.side_old hc h0 hl hz hw (s := .right) k2
    by_cases h3 : h + 1 < low x n l l' .right
    · exact .inr (nb_adj vz ⟨h, .inr ⟨p2 (by omega), q2 h3⟩⟩ b2)
    · have h4 : h ≠ low x n l l' .right - 1 ∨ low x n l l' .right = 0 := by
        by_contra e; rw [not_or, not_not] at e
        exact b4 (by rw [← e.1, k1]; rfl)
      exact .inl ⟨by rw [p1]; omega, by rw [q1]; exact h3⟩

/-- The rim of a child on the boundary of its parent. -/
theorem kid_fol {s : ℕ} {d} (hd : mosaicCaller x (child n s) = some d) (h0 : 0 < (mosaicTrace x n).length) :
    ∃ c z, mosaicCaller x n = some c ∧ mosaicState x n (birthStep x n s) = some z ∧ Fol 1 d.disk.boundary (Link z.disk.boundary) ∧
      range d.disk.dart ⊆ range z.disk.dart := by
  obtain ⟨e, c, hc, he, h1, h2, h3, -⟩ := birth_data hd
  obtain ⟨z, hz, hv, -, hs, -⟩ := step_data hc he
  refine ⟨c, z, hc, hz, ?_, by rw [h1]; exact hs.child⟩
  have vz := valid_state hc h0 hz
  rw [h1]
  cases hst : e.step with
  | face σ r => exact (fol_none (P961.face_child_new hv (oldBoundary_of_subset vz.1 fun _ h => h) hst)).mono (Nat.zero_le _)
  | bridge σ k =>
    have hk := (P1649.bridge_frame hv hst).1
    rw [bridgeBoundaries_of _ x.2.1 z e hv σ k hst]
    refine ⟨[z.disk.boundary[z.disk.boundary.length - 1]?.getD 0], le_rfl, fun v v' ⟨q, a1, a2⟩ b => .inr (nb_adj vz ?_ (by simpa using b))⟩
    rw [P1649.bridgeList_get _ (by omega)] at a1 a2
    split_ifs at a1 with b1 b2
    · rw [ite_eq_left b2] at a2
      split_ifs at a2 with b3
      subst b2
      exact ⟨(z.frame.left.length - 1 - (q + 1)), .inl ⟨by
        rw [← a1]; simp only [SlotFrame.sideList] at hk ⊢; congr 1; omega, a2⟩⟩
    · rw [ite_eq_right b2] at a2
      split_ifs at a2 with b3
      obtain rfl : σ = .right := by cases σ <;> simp_all
      exact ⟨_, .inr ⟨a1, a2⟩⟩

/-- A slot of a state of n' which is still a dart of the disk of n, below it, is on its boundary. The text of `P1981.none_above` for darts. -/
theorem dart_above (D : Draft ch P m x) {n' : S12.Address} (hn : n ∈ callers ch) (hr : readsTarget ch n') {c z y} (hc : mosaicCaller x n = some c)
    (hz : mosaicState x n l = some z) (hy : mosaicState x n' l' = some y) (h : (n' = n ∧ l' ≤ l) ∨ ∃ s, Under (child n' s) n)
    {d} (hdz : d ∈ range z.disk.dart) (h2 : sideNumber d ∈ y.disk.boundary) : sideNumber d ∈ z.disk.boundary := by
  have h0 := trace_pos D hr
  have inj : ∀ {l'' y'} {c' : FanCaller (ST1.representative x.2.1.1.1)}, mosaicCaller x n' = some c' → mosaicState x n' l'' = some y' →
      OldBoundary y'.disk.boundary y'.disk := fun hc' hy' => oldBoundary_of_subset (valid_state hc' h0 hy').1 fun t ht => ht
  rcases h with ⟨rfl, h3⟩ | ⟨s, hu⟩
  · exact old_mem (old_state hc h3 hy hz (inj hc hy)) h2 ⟨d, hdz, rfl⟩
  · obtain ⟨c', hc'⟩ := caller D (kid_mem (P1983.up_mem hu hn))
    obtain ⟨e, c'', hc'', he, k1, k2⟩ := below_birth hu hc
    have hdn := k1 (st_sub hc _ ⟨z, hz, hdz⟩)
    rcases lt_or_ge (birthStep x n' s) l' with h3 | h3
    · obtain ⟨d', hd', hdv'⟩ := slot_of h2
      obtain rfl := P656.sideNumber_injective hdv'
      exact (Set.disjoint_left.mp (at_st hc' h3) (k2 hdn) ⟨y, hy, hd'⟩).elim
    · obtain ⟨d0, hd0, -⟩ := under_some hu hc
      obtain ⟨c1, e1, h4, h5, rfl⟩ := P1647.birth_full hd0
      obtain ⟨z1, hz1, hpe, -⟩ := step_data h4 h5
      obtain ⟨f, hf, hfe⟩ := (P659.event_sub hpe).1
      have h6 := oldBoundary_sub (old_state h4 h3 hy hz1 (inj h4 hy)) hf hfe
      have h7 := P1647.old_under hu hd0 hc (by rw [P505.detachedCaller_disk]; exact h6)
      exact old_mem (old_state hc (Nat.zero_le _) (P874.requestState_zero hc) hz h7) h2 ⟨d, hdz, rfl⟩

/-- **The rim of a caller below n against the states of n.** -/
theorem below_fol (D : Draft ch P m x) (hu : Under n a) (ha : a ∈ callers ch) : a = n ∨ ∀ {d l z}, mosaicCaller x a = some d →
    mosaicState x n l = some z → Fol (8 * a.length) d.disk.boundary (Link z.disk.boundary) := by
  induction hu with
  | refl => exact .inl rfl
  | @tail b a hb hv ih =>
    obtain ⟨r, rfl⟩ := hv
    refine .inr fun {d l z} hd hz => ?_
    have hbm := kid_mem ha
    have hbr := kid_reads D ha
    obtain ⟨c, y, hc, hy, h1, h2⟩ := kid_fol hd (trace_pos D hbr)
    rw [P873.child_length]
    by_cases hbn : b = n
    · subst hbn
      rcases le_or_gt l (birthStep x b r) with hl | hl
      · refine (h1.link (run_fol hc (trace_pos D hbr) hl hz hy) fun v hv hv' => ?_).mono (by omega)
        obtain ⟨t, ht, rfl⟩ := slot_of hv
        exact dart_above D hbm hbr hc hy hz (.inl ⟨rfl, hl⟩) (h2 ht) hv'
      · refine (fol_none fun v hv hv' => ?_).mono (Nat.zero_le _)
        obtain ⟨t, ht, rfl⟩ := slot_of hv
        obtain ⟨t', ht', h3⟩ := slot_of hv'
        obtain rfl := P656.sideNumber_injective h3
        obtain ⟨e, c', hc', he, k1, k2⟩ := below_birth (.refl : Under (child b r) (child b r)) hd
        exact Set.disjoint_left.mp (at_st hc hl) (k2 (k1 (by rw [nameDarts_eq hd]; exact ht))) ⟨z, hz, ht'⟩
    · obtain ⟨s, hs⟩ := (under_strict hb).resolve_left fun h => hbn h.symm
      have hnr := kid_reads D (P1983.up_mem hs hbm)
      have h3 := run_fol hc (trace_pos D hbr) (Nat.zero_le _) (P874.requestState_zero hc) hy
      have h4 := h3.link ((ih hbm).resolve_left hbn hc hz) fun v hv hv' => by
        obtain ⟨t, ht, rfl⟩ := slot_of hv
        exact dart_above D hbm hnr hc (P874.requestState_zero hc) hz (.inr ⟨s, hs⟩)
          ((state_anti hc (Nat.zero_le _) (P874.requestState_zero hc) hy).2 ht) hv'
      refine (h1.link h4 fun v hv hv' => ?_).mono (by omega)
      obtain ⟨t, ht, rfl⟩ := slot_of hv
      exact dart_above D hbm hnr hc hy hz (.inr ⟨s, hs⟩) (h2 ht) hv'

/-- What the interfaces of requests on n need of a list E of slots. -/
structure Placed (K : ℕ) (x : PalmSample) (n : S12.Address) (E : List ℕ) : Prop where
  state : ∀ {l z}, mosaicState x n l = some z → Fol K E (Link z.disk.boundary)
  jump : ∀ {j z e}, mosaicState x n j = some z → (mosaicTrace x n)[j]? = some e →
    (∀ v ∈ E, v ∈ z.disk.boundary → v ∈ e.after.disk.boundary ∨ v ∈ e.child.boundary) ∧ Fol K E (Link e.child.boundary)

theorem placed (D : Draft ch P m x) (hn : n ∈ callers ch) (hne : a ≠ n) (ha : a ∈ callers ch) (hra : ¬ readsTarget ch a) {d}
    (hd : mosaicCaller x a = some d) : Placed (8 * a.length) x n d.disk.boundary := by
  obtain ⟨c, hc⟩ := caller D hn
  have key : ∀ {v}, v ∈ d.disk.boundary → ∃ t ∈ nameDarts x a, sideNumber t = v := fun {v} hv => by
    rw [nameDarts_eq hd]; exact slot_of hv
  rcases P1981.nest D hn ha with h | ⟨s, hu⟩ | ⟨s, hu⟩ | h
  · exact (hne h.symm).elim
  · have hsm := P1983.up_mem hu ha
    have hr := kid_reads D hsm
    obtain ⟨e, c', hc', he, k1, k2⟩ := below_birth hu hd
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    refine ⟨fun {l z} hz => ((below_fol D ((Relation.ReflTransGen.single ⟨s, rfl⟩).trans hu) ha).resolve_left hne) hd hz, fun {j z f} hz hf => ?_⟩
    obtain ⟨z', hz', hv, -, hs, hs'⟩ := step_data hc hf
    cases hz.symm.trans hz'
    have vz := valid_state hc (trace_pos D hr) hz
    have old : OldBoundary z.disk.boundary z.disk := oldBoundary_of_subset vz.1 fun _ h => h
    rcases lt_trichotomy (birthStep x n s) j with hj | hj | hj
    · have h1 := at_st hc hj
      refine ⟨fun v hv hv' => ?_, (fol_none fun v hv hv' => ?_).mono (Nat.zero_le _)⟩ <;>
      · obtain ⟨t, ht, rfl⟩ := key hv
        obtain ⟨t', ht', h3⟩ := slot_of hv'
        obtain rfl := P656.sideNumber_injective h3
        first
          | exact (Set.disjoint_left.mp h1 (k2 (k1 ht)) ⟨z, hz, ht'⟩).elim
          | exact (Set.disjoint_left.mp h1 (k2 (k1 ht)) (P872.at_sub j (child_at hc hf ht'))).elim
    · subst hj
      cases he.symm.trans hf
      refine ⟨fun v hv hv' => .inr ?_, ?_⟩
      · obtain ⟨t, ht, rfl⟩ := key hv
        exact old_mem (P1648.old_child hc hz hf old) hv' ⟨t, k1 ht, rfl⟩
      · obtain ⟨d', hd'⟩ := caller D hsm
        obtain ⟨e', -, -, he', h1, -⟩ := birth_data hd'
        cases he.symm.trans he'
        rw [← h1]
        rcases below_fol D hu ha with rfl | h2
        · cases hd.symm.trans hd'
          exact fol_self.mono (Nat.zero_le _)
        · exact h2 hd (P874.requestState_zero hd')
    · refine ⟨fun v hv hv' => .inl ?_, (fol_none fun v hv hv' => ?_).mono (Nat.zero_le _)⟩
      · obtain ⟨t, ht, rfl⟩ := key hv
        obtain ⟨w, hw, hw'⟩ := P872.at_sub _ (k2 (k1 ht))
        exact old_mem (old_state hc (Nat.le_succ j) hz hs' old) hv' ⟨t, (state_anti hc hj hs' hw).2 hw', rfl⟩
      · obtain ⟨t, ht, rfl⟩ := key hv
        obtain ⟨t', ht', h3⟩ := slot_of hv'
        obtain rfl := P656.sideNumber_injective h3
        exact Set.disjoint_left.mp (at_disj hc hj.ne) (child_at hc hf ht') (k2 (k1 ht))
  · exact (hra (kid_reads D (P1983.up_mem hu hn))).elim
  · have none : ∀ {S : Set _}, S ⊆ nameDarts x n → ∀ v ∈ d.disk.boundary, ¬ ∃ t ∈ S, sideNumber t = v := by
      rintro S hS v hv ⟨t', ht', h3⟩
      obtain ⟨t, ht, rfl⟩ := key hv
      obtain rfl := P656.sideNumber_injective h3
      exact Set.disjoint_left.mp h (hS ht') ht
    refine ⟨fun {l z} hz => (fol_none fun v hv hv' => none (fun t ht => st_sub hc l ⟨z, hz, ht⟩) v hv (slot_of hv')).mono (Nat.zero_le _),
      fun {j z f} hz hf => ⟨fun v hv hv' => (none (fun t ht => st_sub hc j ⟨z, hz, ht⟩) v hv (slot_of hv')).elim,
        (fol_none fun v hv hv' => none ((child_at hc hf).trans ((P872.at_sub j).trans (st_sub hc j))) v hv (slot_of hv')).mono (Nat.zero_le _)⟩⟩

end CriticalFK.P2018
