import CriticalFK.P1797Rim

/-! P1797: consumed slots and the place where they were made; the cuts of a ring. The proofs are those of P1684; the weights need not be even
(`P1629.Full.zero` for `P1630.even`), and the discrepancy part of a formula is read too (`P1629.Full.reads`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1797

section consFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
/-- An entry of a side list of the state in front of the piece. -/
theorem cons_side (N : Nice c x P m) {i r} (hi : (reqs c)[i]? = some r) (h1 : ¬ IsCentral r) (h2 : ∀ a, r ≠ .fresh a) (h3 : ∀ a, r ≠ .terminal a .start) {z}
    (hz : mosaicState x r.address (firstAt x P m (reqs c) i) = some z) {k v b : ℕ} (hb : (sideOf k z.frame)[b]? = some v) :
    Cons c x P m v (ori k (sideOf k z.frame) b v) r.address (firstAt x P m (reqs c) i) := by
  obtain ⟨z', hz', vz, az⟩ := here_state N (first_here hi h1 h2)
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  exact ⟨first_here hi h1 h2, busy_self hi h1 h2, z, hz, side_mem vz hb, .inl ⟨.inl ⟨i, r, hi, h1, h3, rfl⟩, read_side (fun w hw => (az w hw).1) hb⟩⟩

/-- The first entry of a side list is the active slot. -/
theorem side_zero {z : PeelState (ST1.representative x.2.1.1.1)} {k v b : ℕ} (hb : (sideOf k z.frame)[b]? = some v)
    (az : ∀ w ∈ P1629.Full.zero c x P m, w z.frame.active = 0) : b = 0 → ∀ w ∈ P1629.Full.zero c x P m, w v = 0 := by
  rintro rfl w hw
  have : v = z.frame.active := by unfold sideOf at hb; split_ifs at hb <;> simpa using hb.symm
  rw [this]; exact az w hw

/-- **A consumed slot and its place.** -/
theorem consume (N : Nice c x P m) {i k v b : ℕ} (h : (v, b) ∈ P876.interface x P c.key.requests m (i, false, k)) :
    ∃ a T X, Cons c x P m v X a T ∧ Reads c x P m (fullInterface c.key.requests x P m (i, false, k)) k v b X ∧
      (b = 0 → ∀ w ∈ P1629.Full.zero c x P m, w v = 0) := by
  cases hi : (reqs c)[i]? with
  | none =>
    have : (finiteMosaicPieces x P c.key.requests m)[i]? = none := by rw [pieces_get, pieceAt, hi]; rfl
    simp [P876.interface, this] at h
  | some r =>
  rw [interface_at hi] at h
  rw [full_at hi]
  have hv := N.adm.valid i r hi
  simp only [Bool.false_eq_true, ite_false, fullPorts] at h ⊢
  cases r with
  | fresh a => simp [P876.pieceInputs, readMosaicPiece, MosaicPiece.inputs] at h
  | central a u => simp [P876.pieceInputs, readMosaicPiece, MosaicPiece.inputs] at h
  | sweep a t u =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have e1 : P876.pieceInputs (readMosaicPiece x P (reqs c) m i (.sweep a t u)) = z.freshSides w.disk.boundary := by
      change (match (readMosaicPiece x P (reqs c) m i (.sweep a t u)).before, (readMosaicPiece x P (reqs c) m i (.sweep a t u)).after with
        | some z, some w => z.freshSides w.disk.boundary
        | _, _ => []) = _
      rw [hz, hw]
    rw [e1] at h
    obtain ⟨h1, h2, -⟩ := fresh_get h
    have e2 : ((rawPorts (readMosaicPiece x P (reqs c) m i (.sweep a t u)) false)[k]?).getD [] = (sideOf k z.frame).zipIdx := by
      rw [← two_sides z h1]
      change ((((readMosaicPiece x P (reqs c) m i (.sweep a t u)).before.map fun z => _).getD [])[k]?).getD [] = _
      rw [hz]; rfl
    refine ⟨a, _, _, cons_side N hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h) (by rintro _ h; cases h) (by rw [firstAt_eq hi]; exact hz) h2, .inl ⟨_, ?_, h2, rfl⟩, ?_⟩
    · exact e2
    · obtain ⟨z', hz', -, az⟩ := here_state N (first_here (x := x) (P := P) (m := m) hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h))
      rw [firstAt_eq hi] at hz'
      obtain rfl := Option.some.inj (Eq.trans (Eq.symm hz) hz')
      exact side_zero h2 fun w hw => (az w hw).1
  | terminal a t =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have hz' : mosaicState x a (firstAt x P m (reqs c) i) = some z := by rw [firstAt_eq hi]; exact hz
    have H := first_here (x := x) (P := P) (m := m) hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h)
    have hB := busy_self hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h)
    obtain ⟨z', hz1, vz, az⟩ := here_state N H
    obtain rfl := Option.some.inj (hz'.symm.trans hz1)
    obtain ⟨d, hd, h0⟩ := trace_pos N (here_named H)
    have hd : mosaicCaller x a = some d := hd
    have hlast : (readMosaicPiece x P (reqs c) m i (.terminal a t)).last = firstAt x P m (reqs c) i := by rw [firstAt_eq hi]; rfl
    have e1 : P876.pieceInputs (readMosaicPiece x P (reqs c) m i (.terminal a t)) = if firstAt x P m (reqs c) i = 0 ∧ d.fresh = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right] := by
      change (match (readMosaicPiece x P (reqs c) m i (.terminal a t)).after with
        | some w => if (readMosaicPiece x P (reqs c) m i (.terminal a t)).last = 0 ∧ ((mosaicCaller x a).map FanCaller.fresh).getD false = true
          then [w.disk.boundary.zipIdx] else [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
        | none => []) = _
      rw [hz, hlast, hd]; simp only [Option.map_some, Option.getD_some]
    change ∃ a' T X, Cons c x P m v X a' T ∧
      Reads c x P m (((P876.pieceInputs (readMosaicPiece x P (reqs c) m i (.terminal a t)))[k]?).getD []) k v b X ∧ _
    rw [e1] at h ⊢
    split_ifs at h ⊢ with h1
    · -- a fresh disk which is kept whole
      have hk : k = 0 := by
        by_contra hk
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp at h
      subst hk
      simp only [List.getElem?_cons_zero, Option.getD_some] at h ⊢
      have h2 := mem_zip.1 h
      have hdz : z.disk = d.disk := by
        have h3 := P874.requestState_zero hd
        rw [h1.1] at hz'
        obtain rfl := Option.some.inj (hz'.symm.trans h3)
        rfl
      refine ⟨a, _, ori 0 z.disk.boundary b v, ⟨H, hB, z, hz', List.mem_of_getElem? h2, .inr ⟨h1.1, d, b, hd, hdz ▸ h2, ?_⟩⟩, .inl ⟨_, rfl, h2, rfl⟩, ?_⟩
      · rw [← hdz]; rfl
      · rintro rfl w hw
        exact hw _ (.inr ⟨_, List.mem_of_getElem? hi, d, hd, hdz ▸ h2⟩)
    · have hK : Known c x a := by
        by_cases ht : t = .start
        · subst ht
          have h4 : firstAt x P m (reqs c) i = 0 := by rw [firstAt_eq hi]; rfl
          refine .inr ⟨d, hd, ?_⟩
          simpa using fun h => h1 ⟨h4, h⟩
        · exact .inl ⟨i, _, hi, by rintro ⟨_, _, h⟩; (cases h), by rintro _ h; (cases h; exact ht rfl), rfl⟩
      have hk : k = 0 ∨ k = 1 := by
        by_contra hk
        push Not at hk
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        simp at h
      rcases hk with rfl | rfl
      · simp only [List.getElem?_cons_zero, Option.getD_some] at h ⊢
        have h2 := mem_zip.1 h
        obtain ⟨U, hU, G⟩ := read_left (c := c) (P := P) (m := m) (z := z) (by simp) h2
        refine ⟨a, _, _, ⟨H, hB, z, hz', hU.mem vz, .inl ⟨hK, U, hU, G⟩⟩, .inl ⟨_, rfl, h2, rfl⟩, ?_⟩
        rintro rfl w hw
        obtain rfl : z.frame.active = v := by simpa using h2
        exact (az w hw).1
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h ⊢
        have h2 := mem_zip.1 h
        obtain ⟨U, hU, G⟩ := read_right (P := P) (m := m) (fun w hw => (az w hw).1) h2
        refine ⟨a, _, _, ⟨H, hB, z, hz', hU.mem vz, .inl ⟨hK, U, hU, G⟩⟩, .inl ⟨_, rfl, h2, rfl⟩, ?_⟩
        rintro rfl w hw
        obtain rfl : z.frame.active = v := by simpa using h2
        exact (az w hw).1
  | bridge a ε =>
    obtain ⟨z, e, hz, he, hb, hev⟩ := jump_before hi rfl hv
    rw [← firstAt_eq hi] at hz he
    have e1 : P876.pieceInputs (readMosaicPiece x P (reqs c) m i (.bridge a ε)) =
        (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold P876.pieceInputs MosaicPiece.inputs
      simp only [request_eq, hb, hev, List.head?_cons]
      simp [Function.comp_def]
    simp only [request_eq]
    rw [e1] at h ⊢
    have mem : ∀ v' b', (v', b') ∈ (((z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0))[k]?).getD [] →
        b' = 0 ∧ v' ∈ z.disk.boundary ∧ v' ∉ e.after.disk.boundary ++ e.child.boundary := by
      intro v' b' h
      rw [List.getElem?_map] at h
      cases hk : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
      | none => simp [hk] at h
      | some L =>
        simp only [hk, Option.map_some, Option.getD_some, List.mem_map] at h
        obtain ⟨⟨v1, b1⟩, h1, h2⟩ := h
        cases h2
        obtain ⟨-, h3, h4⟩ := fresh_get (z := z) (E := e.after.disk.boundary ++ e.child.boundary) (k := k) (v := v1) (b := b1) (by rw [hk]; exact h1)
        obtain ⟨z', hz1, vz, -⟩ := here_state N (first_here (x := x) (P := P) (m := m) hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h))
        obtain rfl := Option.some.inj (hz.symm.trans hz1)
        exact ⟨rfl, side_mem vz h3, h4⟩
    obtain ⟨rfl, h1, h2⟩ := mem v b h
    obtain ⟨wv, U, hU, G⟩ := glued_place N hi hz he hb hev h1 h2
    refine ⟨a, _, U, ⟨first_here hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h), busy_self hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h), z, hz, h1,
      .inl ⟨.inl ⟨i, _, hi, by rintro ⟨_, _, h⟩; (cases h), by rintro _ h; (cases h), rfl⟩, U, hU, Near.refl _⟩⟩, .inr ⟨rfl, wv, fun w hw => ?_, G⟩, fun _ => wv⟩
    rw [total_apply]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨v', h3, rfl⟩ := List.mem_map.1 hy
    obtain ⟨⟨v1, b1⟩, h4, rfl⟩ := List.mem_map.1 h3
    obtain ⟨-, h5, h6⟩ := mem v1 b1 (List.mem_filter.1 h4).1
    exact (glued_place N hi hz he hb hev h5 h6).1 w hw
  | face a ε | chunk a ε t u =>
    obtain ⟨z, e, hz, he, hb, hev⟩ := jump_before hi rfl hv
    rw [← firstAt_eq hi] at hz he
    have h0 : (v, b) ∈ ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD [] := by
      have hq := h
      unfold P876.pieceInputs MosaicPiece.inputs at hq
      simp only [request_eq, hb, hev, List.head?_cons] at hq
      split_ifs at hq
      · exact hq
      · simp at hq
    obtain ⟨h1, h2, -⟩ := fresh_get h0
    refine ⟨a, _, _, cons_side N hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h) (by rintro _ h; cases h) hz h2, .inl ⟨_, ?_, h2, rfl⟩, ?_⟩
    swap
    · obtain ⟨z', hz', -, az⟩ := here_state N (first_here (x := x) (P := P) (m := m) hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h))
      obtain rfl := Option.some.inj (Eq.trans (Eq.symm hz) hz')
      exact side_zero h2 fun w hw => (az w hw).1
    unfold rawPorts
    simp only [request_eq, hb, Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false]
    exact two_sides z h1

end consFile

section meetFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address} {l T v : ℕ} {U X : Crd}
/-- A place on the rim of the caller which consumes. -/
theorem meet_own (N : Nice c x P m) (hC : Cons c x P m v X a T) {d r} (hd : mosaicCaller x a = some d) (hr : d.disk.boundary[r]? = some v) :
    Near c x P m (lev c) X (crn d.disk.boundary r) := by
  obtain ⟨H, hb, z, hz, hv, ⟨hK, U', hU', G⟩ | ⟨-, d', r', hd', hr', rfl⟩⟩ := hC
  · obtain ⟨z0, U0, hz0, -, hU0, G0⟩ := slot_first N hb hK hd hr
    obtain ⟨U1, hU1, G1⟩ := slot_along N (here_zero N H) H (Nat.zero_le _) hz0 hz hU0 hv
    obtain ⟨z', hz', vz, -⟩ := here_state N H
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    obtain rfl := hU1.unique vz hU'
    have h1 : 0 < dep c := by unfold dep; omega
    have G2 : Near c x P m (dep c + 4) X U0 := (G.mono (Nat.zero_le _)).trans G1
    exact ((G2.mono (show _ ≤ dep c + (reqs c).length + 5 by omega)).trans (G0.mono (by omega))).mono (by unfold lev; omega)
  · obtain rfl := Option.some.inj (hd.symm.trans hd')
    rw [(List.getElem?_inj (List.getElem?_eq_some_iff.1 hr).1 (P656.boundary_nodup _ (P1647.mosaic_valid hd).1)).1 (hr.trans hr'.symm)]
    exact Near.refl _

/-- **From a state of a caller above, or of the caller itself.** -/
theorem meet_state (N : Nice c x P m) (H : Here c x P m n l) {z} (hz : mosaicState x n l = some z) (hU : Slot z v U) (hC : Cons c x P m v X a T)
    (hl : (a = n ∧ l ≤ T ∧ 0 < l) ∨ ∃ s, Under (child n s) a ∧ l ≤ birthStep x n s) : Near c x P m (far c a) X U := by
  obtain ⟨HT, hb, w, hw, hv, hX⟩ := id hC
  obtain ⟨z', hz', vz, -⟩ := here_state N H
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  rcases hl with ⟨rfl, h1, h2⟩ | ⟨s, hu, h1⟩
  · rcases hX with ⟨-, U', hU', G⟩ | ⟨rfl, -⟩
    · obtain ⟨U1, hU1, G1⟩ := slot_along N H HT h1 hz hw hU hv
      obtain ⟨w', hw', vw, -⟩ := here_state N HT
      obtain rfl := Option.some.inj (hw.symm.trans hw')
      obtain rfl := hU1.unique vw hU'
      have := lev_le (c := c) a
      exact ((G.mono (Nat.zero_le _)).trans G1).mono (by unfold far lev at *; omega)
    · omega
  · -- below
    obtain ⟨da, hda, -⟩ := trace_pos N (here_named HT)
    obtain ⟨d0, hd0, -⟩ := under_some hu hda
    have O1 : P799.OldBoundary z.disk.boundary da.disk := by
      obtain ⟨c', e, hc', he, hde, -⟩ := P1648.birth_call hd0
      obtain ⟨y, hy, -⟩ := step_data hc' he
      have O := P1648.old_child hc' hy he (old_at N H hz h1 hy)
      refine P1648.old_down hd0 ?_ hu hda
      rw [hde, P505.detachedCaller_disk]; exact O
    have hsub : range w.disk.dart ⊆ range da.disk.dart := by
      rw [← nameDarts_eq hda]
      exact fun d hd => st_sub hda T ⟨w, hw, hd⟩
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 (old_slot O1 hsub (hU.mem vz) hv)
    have G1 := slot_down N H hz hU hu hb h1 hda hr
    exact (((meet_own N hC hda hr).mono (lev_le a)).trans G1).mono (by unfold far; omega)

/-- **From the rim of a caller above, or of the caller itself.** -/
theorem meet_rim (N : Nice c x P m) {d r} (hd : mosaicCaller x n = some d) (hr : d.disk.boundary[r]? = some v) (hC : Cons c x P m v X a T)
    (hu : Under n a) : Near c x P m (far c a) X (crn d.disk.boundary r) := by
  rcases under_strict hu with rfl | ⟨s, hs⟩
  · exact (meet_own N hC hd hr).mono ((lev_le n).trans (by unfold far; omega))
  · have hbs : Busy c (child n s) := by
      obtain ⟨j, r, h1, h2, h3, h4⟩ := hC.2.1
      exact ⟨j, r, h1, h2, h3, hs.trans h4⟩
    obtain ⟨z0, U0, hz0, -, hU0, G0⟩ := slot_first N hbs.up (known_child N hbs) hd hr
    obtain ⟨T0, H0⟩ := hbs.up.here N
    -- the state 0 is measured, and the child is born later
    obtain ⟨HT, hb, w, hw, hv, hX⟩ := id hC
    obtain ⟨da, hda, -⟩ := trace_pos N (here_named HT)
    obtain ⟨d0, hd0, -⟩ := under_some hs hda
    obtain ⟨z', hz', vz, -⟩ := here_state N (here_zero N H0)
    obtain rfl := Option.some.inj (hz0.symm.trans hz')
    have O1 : P799.OldBoundary z0.disk.boundary da.disk := by
      obtain ⟨c', e, hc', he, hde, -⟩ := P1648.birth_call hd0
      obtain ⟨y, hy, -⟩ := step_data hc' he
      have O := P1648.old_child hc' hy he (old_at N (here_zero N H0) hz0 (Nat.zero_le _) hy)
      refine P1648.old_down hd0 ?_ hs hda
      rw [hde, P505.detachedCaller_disk]; exact O
    have hsub : range w.disk.dart ⊆ range da.disk.dart := by
      rw [← nameDarts_eq hda]
      exact fun d hd => st_sub hda T ⟨w, hw, hd⟩
    obtain ⟨r1, hr1⟩ := List.mem_iff_getElem?.1 (old_slot O1 hsub (hU0.mem vz) hv)
    have G1 := slot_down N (here_zero N H0) hz0 hU0 hs hb (Nat.zero_le _) hda hr1
    have G2 := ((meet_own N hC hda hr1).mono (lev_le a)).trans G1
    exact (G2.trans (G0.mono (le_trans (by unfold lev; omega) ((lev_le a).trans (Nat.le_succ _))))).mono (by unfold far; omega)

/-- **Where a new slot is consumed.** `v` is a slot of the state `l` of `n` and not of an earlier state `i0`. -/
theorem where_new (N : Nice c x P m) (hn : Named (reqs c) n) {i0} (hi : i0 ≤ l) {y z} (hy : mosaicState x n i0 = some y) (hz : mosaicState x n l = some z)
    (h1 : v ∈ z.disk.boundary) (h2 : v ∉ y.disk.boundary) (hC : Cons c x P m v X a T) :
    (a = n ∧ i0 < T) ∨ ∃ s, Under (child n s) a ∧ l ≤ birthStep x n s := by
  obtain ⟨HT, hb, w, hw, hv, -⟩ := hC
  obtain ⟨d, hd, -⟩ := trace_pos N hn
  obtain ⟨da, hda, -⟩ := trace_pos N (here_named HT)
  obtain ⟨t, h3, rfl⟩ := P1647.slot_of h1
  have h4 : t ∈ range y.disk.dart := (state_anti hd hi hy hz).2 h3
  rcases P1648.new_seen N.sit (births_of N.sit N.adm.unique) hn (here_named HT) hy h4 h2 hw hv with h | ⟨s, hs⟩
  · exact .inl h
  · refine .inr ⟨s, hs, ?_⟩
    by_contra hlt
    obtain ⟨e, d', hd', he, k1, k2⟩ := below_birth hs hda
    have h5 : t ∈ nameDarts x a := by
      obtain ⟨t', h6, h7⟩ := P1647.slot_of hv
      rw [← P656.sideNumber_injective h7]
      exact st_sub hda T ⟨w, hw, h6⟩
    have h6 := k2 (k1 h5)
    obtain ⟨y1, hy1, -, -, -, hy2⟩ := step_data hd he
    obtain ⟨y2, e2, -, he2, -, h7⟩ := h6
    obtain rfl := Option.some.inj (he.symm.trans he2)
    exact h7 ((state_anti hd (by omega) hy2 hz).2 h3)

end meetFile

section ringFile
open I01 S03 P872 P873 P875 P1514 P965 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
open P1345 (Tiled loAt hiAt loAt_eq hiAt_eq outerAt_cut)
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
/-- **A cut of a ring** is the sum of the slices in front of it. -/
theorem cut_fair {R : Finset ℕ} {M : ℕ} {a : ℕ → ℝ} {r : RingPanel (ST1.representative x.2.1.1.1)}
    (H : Tiled R (loAt x P m (reqs c)) (hiAt x P m (reqs c)) M a) (hR : ∀ i ∈ R, ∃ q, (reqs c)[i]? = some q ∧ q.isChunk = true)
    (h1 : ∀ i ∈ R, ∀ b w, slots x P m (reqs c) i b w = ∑ o ∈ span x P m (reqs c) i, cell r b w o)
    (h2 : ∀ i ∈ R, innerAt x P m (reqs c) i = (innerBefore r (hiAt x P m (reqs c) i) : ℤ) - innerBefore r (loAt x P m (reqs c) i)) {i0} (h0 : i0 ∈ R) :
    (Fair c x P m (cutd c) (outs r (loAt x P m (reqs c) i0)) ∧ Fair c x P m (cutd c) (outs r (hiAt x P m (reqs c) i0))) ∧
      Fair c x P m (cutd c) (inns r (loAt x P m (reqs c) i0)) ∧ Fair c x P m (cutd c) (inns r (hiAt x P m (reqs c) i0)) := by
  have hs : ∀ i ∈ R, ∀ b w, slots x P m (reqs c) i b w =
      (∑ o ∈ Finset.range (hiAt x P m (reqs c) i), cell r b w o) - ∑ o ∈ Finset.range (loAt x P m (reqs c) i), cell r b w o := by
    intro i hi b w
    obtain ⟨q, hq, -⟩ := hR i hi
    rw [h1 i hi, span_eq hq, ← loAt_eq hq, ← hiAt_eq hq, Finset.sum_Ico_eq_sub _ (H.pos i hi).le]
  have ho : ∀ i ∈ R, outerAt x P m (reqs c) i = (hiAt x P m (reqs c) i : ℤ) - loAt x P m (reqs c) i := fun i hi => outerAt_cut i (H.pos i hi).le
  set S := R.filter fun i => a i < a i0 with hS
  have hSR : ∀ i ∈ S, i ∈ R := fun i hi => (Finset.mem_filter.1 hi).1
  obtain ⟨G1, G2⟩ := good_slices (x := x) (P := P) (m := m) (s := S) fun i hi => hR i (hSR i hi)
  have L1 : Fair c x P m ((reqs c).length + 1) (outs r (loAt x P m (reqs c) i0)) := by
    refine (fair_good G1).congr ?_ fun w _ => ?_
    · have := H.below h0 (fun t => (t : ℤ))
      simp only [Nat.cast_zero, sub_zero] at this
      exact this.trans (Finset.sum_congr rfl fun i hi => (ho i (hSR i hi)).symm)
    · have := H.below h0 (fun t => ∑ o ∈ Finset.range t, cell r true w o)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at this
      exact this.trans (Finset.sum_congr rfl fun i hi => (hs i (hSR i hi) true w).symm)
  have L2 : Fair c x P m ((reqs c).length + 1) (inns r (loAt x P m (reqs c) i0)) := by
    refine (fair_good G2).congr ?_ fun w _ => ?_
    · have := H.below h0 (fun t => (innerBefore r t : ℤ))
      simp only [before_zero, Nat.cast_zero, sub_zero] at this
      exact this.trans (Finset.sum_congr rfl fun i hi => (h2 i (hSR i hi)).symm)
    · have := H.below h0 (fun t => ∑ o ∈ Finset.range t, cell r false w o)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at this
      exact this.trans (Finset.sum_congr rfl fun i hi => (hs i (hSR i hi) false w).symm)
  obtain ⟨q, hq, hc⟩ := hR i0 h0
  refine ⟨⟨L1.mono (Nat.le_succ _), ?_⟩, L2.mono (Nat.le_succ _), ?_⟩
  · refine (L1.add ((fair_good (good_outer hq hc)).mono (Nat.zero_le _))).congr ?_ fun w _ => ?_
    · change (hiAt x P m (reqs c) i0 : ℤ) = loAt x P m (reqs c) i0 + outerAt x P m (reqs c) i0
      rw [ho i0 h0]; ring
    · change (∑ o ∈ Finset.range (hiAt x P m (reqs c) i0), cell r true w o) = (∑ o ∈ Finset.range (loAt x P m (reqs c) i0), cell r true w o) + slots x P m (reqs c) i0 true w
      rw [hs i0 h0]; ring
  · refine (L2.add ((fair_good (good_inner hq hc)).mono (by omega))).congr ?_ fun w _ => ?_
    · change (innerBefore r (hiAt x P m (reqs c) i0) : ℤ) = innerBefore r (loAt x P m (reqs c) i0) + innerAt x P m (reqs c) i0
      rw [h2 i0 h0]; ring
    · change (∑ o ∈ Finset.range (hiAt x P m (reqs c) i0), cell r false w o) = (∑ o ∈ Finset.range (loAt x P m (reqs c) i0), cell r false w o) + slots x P m (reqs c) i0 false w
      rw [hs i0 h0]; ring

section words
variable {r : RingPanel (ST1.representative x.2.1.1.1)} {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ}
/-- Begin of the outer labels of a slice. -/
theorem outs_front (H : P1646.Ring r rev k l f g) {lo hi N : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ k) (F1 : Fair c x P m N (outs r lo)) (F2 : Fair c x P m N (outs r hi))
    (F : Fair c x P m N (pre f k)) : Fair c x P m (N + 2) (pre f (if rev then k - hi else lo)) := by
  cases rev with
  | false => exact (F1.mono (by omega)).congr rfl fun w _ => by rw [outs_pre H (h1.trans h2)]; rfl
  | true =>
    refine (F.sub F2).congr ?_ fun w _ => ?_
    · change ((k - hi : ℕ) : ℤ) = k - hi; omega
    · change _ = (pre f k).2 w - (outs r hi).2 w
      rw [outs_pre H h2]; simp

theorem inns_front (H : P1646.Ring r rev k l f g) (hk : 0 < k) {lo hi N : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ k) (F1 : Fair c x P m N (inns r lo)) (F2 : Fair c x P m N (inns r hi))
    (F : Fair c x P m N (pre g l)) : Fair c x P m (N + 2) (pre g (if rev then l - innerBefore r hi else innerBefore r lo)) := by
  cases rev with
  | false => exact (F1.mono (by omega)).congr rfl fun w _ => by rw [(inns_pre H hk (h1.trans h2) w).2]; rfl
  | true =>
    refine (F.sub F2).congr ?_ fun w _ => ?_
    · have := (inns_pre H hk h2 0).1
      change ((l - innerBefore r hi : ℕ) : ℤ) = l - innerBefore r hi; omega
    · change _ = (pre g l).2 w - (inns r hi).2 w
      rw [(inns_pre H hk h2 w).2]; simp

end words
end ringFile

end CriticalFK.P1797
