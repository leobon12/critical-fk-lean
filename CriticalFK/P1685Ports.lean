import CriticalFK.P1685Slots

/-! P1685: a slot in front of a matched slot of an interface was made or used by the same piece. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1685
open I01 S03 ST1 S08 P872 P1312 P875 P1630

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i : ℕ} {p : MosaicPiece x}

theorem taboo_frame (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some p) {z} (hz : p.before = some z ∨ p.after = some z)
    {v : ℕ} (hv : v = z.frame.active ∨ v = z.frame.target) : Taboo c x P m v :=
  .inl (.inl (.inl ⟨p, List.mem_of_getElem? hp, z, hz, hv⟩))

theorem taboo_gone (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some p) (hj : p.request.isJump = true) {z e}
    (hz : p.before = some z) (he : e ∈ p.events) {v : ℕ} (h1 : v ∈ z.disk.boundary) (h2 : v ∉ e.after.disk.boundary)
    (h3 : v ∉ e.child.boundary) : Taboo c x P m v :=
  .inl (.inl (.inr (.inl ⟨p, List.mem_of_getElem? hp, hj, z, hz, e, he, List.mem_append_left _ h1, h2, h3⟩)))

theorem fresh_get {z : PeelState (representative x.2.1.1.1)} {old : List ℕ} {k v d : ℕ}
    (h : (v, d) ∈ ((z.freshSides old)[k]?).getD []) : ∃ s, (v, d) ∈ sideLabels z.frame s ∧ v ∉ old ∧
      ∀ q, q ∈ ([sideLabels z.frame .left, sideLabels z.frame .right][k]?).getD [] → q ∈ sideLabels z.frame s := by
  rcases k with _ | _ | k
  · have h' : (v, d) ∈ (sideLabels z.frame .left).filter (fun a => a.1 ∉ old) := h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h'
    exact ⟨.left, h1, of_decide_eq_true h2, fun q hq => hq⟩
  · have h' : (v, d) ∈ (sideLabels z.frame .right).filter (fun a => a.1 ∉ old) := h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h'
    exact ⟨.right, h1, of_decide_eq_true h2, fun q hq => hq⟩
  · simp [PeelState.freshSides] at h

theorem side_boundary {z : PeelState (representative x.2.1.1.1)} (hz : z.Valid) {s : F14.Side} {v d : ℕ}
    (h : (v, d) ∈ sideLabels z.frame s) : v ∈ z.disk.boundary := by
  rcases P1649.mem_sideLabels.1 h with ⟨-, h⟩ | ⟨g, -, h⟩
  · exact (P1649.mem_boundary hz).2 (.inl h)
  · exact (P1649.mem_boundary hz).2 (.inr (.inr ⟨s, g, h⟩))

theorem side_count (b : SlotFrame) (s : F14.Side) (hs : (b.sideList s).Nodup) {v : ℕ} (hv : v ≠ b.active) :
    ((sideLabels b s).map Prod.fst).count v ≤ 1 := by
  unfold sideLabels
  rw [List.zipIdx_map_fst, List.count_cons_of_ne (Ne.symm hv), List.count_reverse]
  exact List.nodup_iff_count_le_one.1 hs v

/-- A slot of a side which is still there at the end of a run, and is not active or target there, is low. -/
theorem stay {a : S12.Address} {d} (hc : mosaicCaller x a = some d) (h0 : 0 < (mosaicTrace x a).length) {l r : ℕ} (hl : l ≤ r)
    {z w} (hz : mosaicState x a l = some z) (hw : mosaicState x a r = some w) {s : F14.Side} {h v : ℕ}
    (hv : (z.frame.sideList s)[h]? = some v) (h1 : v ∈ w.disk.boundary) (h2 : v ≠ w.frame.active) (h3 : v ≠ w.frame.target) :
    h < P965.low x a l r s := by
  have vz := P1649.valid_state hc h0 hz
  rcases (P1649.mem_boundary (P1649.valid_state hc h0 hw)).1 h1 with h | h | ⟨s', h', h⟩
  · exact absurd h h2
  · exact absurd h h3
  · obtain ⟨g1, g2⟩ := P1649.side_old hc h0 hl hz hw h
    have g3 := g1.1 ((P1649.mem_boundary vz).2 (.inr (.inr ⟨s, _, hv⟩)))
    obtain ⟨rfl, rfl⟩ := P1230.sides_disjoint vz.2.1 hv (g2 g3)
    exact g3

section port
variable (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some p) (hv : p.Valid P (mosaicRequests c.key.requests) m)
include hp hv

/-- **Created interfaces.** -/
theorem port_out {k v d n d' : ℕ} (h1 : (v, d) ∈ (p.outputs[k]?).getD []) (h2 : (n, d') ∈ ((fullPorts p true)[k]?).getD [])
    (hd : d' ≤ d) (hn : ¬ Taboo c x P m n) : On p n := by
  by_cases hq : p.request.isChunk = true
  · -- the interfaces of a slice
    have e : fullPorts p true = [p.panel.interface p.outerStart p.outerStop true, p.panel.interface p.outerStart p.outerStop false] := by
      cases hr : p.request <;> rw [hr] at hq <;> simp [MosaicRequest.isChunk] at hq <;> simp [fullPorts, rawPorts, hr]
    rw [e] at h2
    rcases k with _ | _ | k
    · exact slice_on hp hv hq (o := true) (List.mem_map.2 ⟨_, h2, rfl⟩)
    · exact slice_on hp hv hq (o := false) (List.mem_map.2 ⟨_, h2, rfl⟩)
    · simp at h2
  by_cases hs : p.request.isSweep = true
  · obtain ⟨a, ca, l, r, z, w, hc, hlr, h0, hz, hw, hb, ha, ⟨t, u, hr⟩, H⟩ := sweep_data hp hv hs
    have e1 : p.outputs = w.freshSides z.disk.boundary := by simp [MosaicPiece.outputs, hr, hb, ha]
    have e2 : fullPorts p true = [sideLabels w.frame .left, sideLabels w.frame .right] := by simp [fullPorts, rawPorts, hr, ha]
    rw [e1] at h1
    rw [e2] at h2
    obtain ⟨s, h3, h4, h5⟩ := fresh_get h1
    have vw := P1649.valid_state hc h0 hw
    have h6 := h5 _ h2
    rcases P1649.mem_sideLabels.1 h6 with ⟨-, h⟩ | ⟨g', g1, g2⟩
    · exact absurd (taboo_frame hp (.inr ha) (.inl h)) hn
    refine H n fun h7 => ?_
    have h8 := (P1649.side_old hc h0 hlr.le hz hw g2).1.1 (h7.2 (side_boundary vw h6))
    rcases P1649.mem_sideLabels.1 h3 with ⟨h9, -⟩ | ⟨g, g3, g4⟩
    · have := (List.getElem?_eq_some_iff.1 g2).1; omega
    · exact h4 ((P1649.side_old hc h0 hlr.le hz hw g4).1.2 (by omega))
  · cases hr : p.request <;> rw [hr] at hq hs <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep] at hq hs <;>
      simp [MosaicPiece.outputs, hr] at h1

/-- **Consumed interfaces.** -/
theorem port_in (hT : ∀ a t, p.request = .terminal a t → ∃ z, p.after = some z ∧ 0 < z.disk.filling.1)
    {k v d n d' : ℕ} (h1 : (v, d) ∈ ((P876.pieceInputs p)[k]?).getD []) (h2 : (n, d') ∈ ((fullPorts p false)[k]?).getD [])
    (hd : d' ≤ d) (hn : ¬ Taboo c x P m n) : On p n := by
  rw [installed] at h1
  by_cases hs : p.request.isSweep = true
  · obtain ⟨a, ca, l, r, z, w, hc, hlr, h0, hz, hw, hb, ha, ⟨t, u, hr⟩, H⟩ := sweep_data hp hv hs
    have e1 : p.inputs = z.freshSides w.disk.boundary := by simp [MosaicPiece.inputs, hr, hb, ha]
    have e2 : fullPorts p false = [sideLabels z.frame .left, sideLabels z.frame .right] := by simp [fullPorts, rawPorts, hr, hb]
    rw [e1] at h1
    rw [e2] at h2
    obtain ⟨s, h3, h4, h5⟩ := fresh_get h1
    have vz := P1649.valid_state hc h0 hz
    have vw := P1649.valid_state hc h0 hw
    have h6 := h5 _ h2
    rcases P1649.mem_sideLabels.1 h6 with ⟨-, h⟩ | ⟨g', g1, g2⟩
    · exact absurd (taboo_frame hp (.inl hb) (.inl h)) hn
    refine H n fun h7 => ?_
    have h8 := stay hc h0 hlr.le hz hw g2 (h7.1 (side_boundary vz h6)) (fun h => hn (taboo_frame hp (.inr ha) (.inl h)))
      fun h => hn (taboo_frame hp (.inr ha) (.inr h))
    rcases P1649.mem_sideLabels.1 h3 with ⟨h9, -⟩ | ⟨g, g3, g4⟩
    · have := (List.getElem?_eq_some_iff.1 g2).1; omega
    · exact h4 ((P1649.mem_boundary vw).2 (.inr (.inr ⟨s, g, P1649.side_new hc h0 hlr.le hz hw g4 (by omega)⟩)))
  by_cases hj : p.request.isJump = true
  · obtain ⟨a, ca, l, z, e, hc, hz, he, hE, hx, hb, ha, hev, hch⟩ := jump_data hp hv hj
    have hem : e ∈ p.events := by rw [hev]; exact List.mem_singleton_self _
    cases hr : p.request with
    | bridge a ε =>
      have e1 : p.inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
        simp [MosaicPiece.inputs, hr, hb, hev]
      have e2 : fullPorts p false = p.inputs := by simp [fullPorts, hr, installed x p]
      rw [e2, e1] at h2
      rw [List.getElem?_map] at h2
      obtain ⟨L, hL, hnL⟩ : ∃ L, (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? = some L ∧
          (n, d') ∈ L.map fun a => (a.1, 0) := by
        cases hL : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
        | none => simp [hL] at h2
        | some L => exact ⟨L, rfl, by simpa [hL] using h2⟩
      obtain ⟨⟨n', d₀⟩, h3, h4⟩ := List.mem_map.1 hnL
      obtain rfl : n' = n := congrArg Prod.fst h4
      obtain ⟨s, h5, h6, -⟩ := fresh_get (z := z) (k := k) (v := n') (d := d₀) (by rw [hL]; exact h3)
      rw [List.mem_append, not_or] at h6
      exact absurd (taboo_gone hp hj hb hem (side_boundary hE.1 h5) h6.1 h6.2) hn
    | face a ε | chunk a ε t u =>
      have e1 : p.inputs = if p.holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        simp [MosaicPiece.inputs, hr, hb, hev]
      have e2 : fullPorts p false = [sideLabels z.frame .left, sideLabels z.frame .right] := by simp [fullPorts, rawPorts, hr, hb]
      rw [e1] at h1
      rw [e2] at h2
      split_ifs at h1
      swap
      · simp at h1
      obtain ⟨s, h3, h4, h5⟩ := fresh_get h1
      rw [List.mem_append, not_or] at h4
      obtain ⟨q, q1, q2⟩ := gone hE
      have hvq : v = z.frame.active := by
        rcases q1 v (side_boundary hE.1 h3) h4.1 h4.2 with h | h
        · exact h
        · exact h.trans (q2 (hch (by rw [hr]; rfl)).1)
      have hd0 : d = 0 := by
        rcases P1649.mem_sideLabels.1 h3 with ⟨h, -⟩ | ⟨g, -, h⟩
        · exact h
        · exact absurd hvq (P1649.active_side hE.1.2.1 h)
      rcases P1649.mem_sideLabels.1 (h5 _ h2) with ⟨-, h⟩ | ⟨g, h6, h7⟩
      · exact absurd (taboo_frame hp (.inl hb) (.inl h)) hn
      · have := (List.getElem?_eq_some_iff.1 h7).1; omega
    | _ => rw [hr] at hj; cases hj
  cases hr : p.request with
  | terminal a t =>
    have e2 : fullPorts p false = p.inputs := by simp [fullPorts, rawPorts, hr]
    rw [e2] at h2
    obtain ⟨z, hz, h0⟩ := hT a t hr
    obtain ⟨L, hL, hnL⟩ : ∃ L ∈ p.inputs, (n, d') ∈ L := by
      cases hL : p.inputs[k]? with
      | none => simp [hL] at h2
      | some L => exact ⟨L, List.mem_of_getElem? hL, by simpa [hL] using h2⟩
    obtain ⟨-, hp'⟩ := piece_read hp
    rw [hr] at hp'
    have hz' : mosaicState x a p.first = some z := by rw [← hz, hp']; rfl
    have hl := P1312.terminal_piece hr hz hz' h0 (.inr hL) hnL
    refine ⟨?_, hl⟩
    obtain ⟨d₀, hc⟩ := caller_of_state (x := x) (n := a) (l := p.first) (by rw [hz']; rfl)
    refine boundary_real (D := z.disk) ?_
    simp only [MosaicPiece.inputs, hr, hz] at hL
    split_ifs at hL
    · obtain rfl := List.mem_singleton.1 hL
      exact List.fst_mem_of_mem_zipIdx hnL
    refine frame_boundary hc hz' h0 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · have h1 := List.fst_mem_of_mem_zipIdx hnL
      rw [List.mem_append, List.mem_cons, List.mem_reverse, List.mem_singleton] at h1
      rcases h1 with (h | h) | h
      · exact .inl h
      · exact .inr (.inr ⟨.left, h⟩)
      · exact .inr (.inl h)
    · rcases side_mem hnL with h | h
      · exact .inl h
      · exact .inr (.inr ⟨_, h⟩)
  | sweep => rw [hr] at hs; exact absurd rfl hs
  | bridge | face | chunk => rw [hr] at hj; exact absurd rfl hj
  | _ => simp [MosaicPiece.inputs, hr] at h1

/-- Every slot without a role stands at most once in a full interface. -/
theorem port_count {k n : ℕ} (o : Bool) (hn : ¬ Taboo c x P m n) : ((((fullPorts p o)[k]?).getD []).map Prod.fst).count n ≤ 1 := by
  have two : ∀ {z : PeelState (representative x.2.1.1.1)} {a l d}, mosaicCaller x a = some d → mosaicState x a l = some z →
      (p.before = some z ∨ p.after = some z) →
      ((([sideLabels z.frame .left, sideLabels z.frame .right][k]?).getD []).map Prod.fst).count n ≤ 1 := by
    intro z a l d hc hz hb
    have h1 := (state_nodup hc hz).2
    have h2 : n ≠ z.frame.active := fun h => hn (taboo_frame hp hb (.inl h))
    rcases k with _ | _ | k
    · exact side_count _ .left (h1 _) h2
    · exact side_count _ .right (h1 _) h2
    · simp
  by_cases hs : p.request.isSweep = true
  · obtain ⟨a, ca, l, r, z, w, hc, hlr, h0, hz, hw, hb, ha, ⟨t, u, hr⟩, H⟩ := sweep_data hp hv hs
    cases o with
    | true =>
      have e2 : fullPorts p true = [sideLabels w.frame .left, sideLabels w.frame .right] := by simp [fullPorts, rawPorts, hr, ha]
      rw [e2]; exact two hc hw (.inr ha)
    | false =>
      have e2 : fullPorts p false = [sideLabels z.frame .left, sideLabels z.frame .right] := by simp [fullPorts, rawPorts, hr, hb]
      rw [e2]; exact two hc hz (.inl hb)
  by_cases hq : o = true ∧ p.request.isChunk = true
  · obtain ⟨rfl, hq⟩ := hq
    have e : fullPorts p true = [p.panel.interface p.outerStart p.outerStop true, p.panel.interface p.outerStart p.outerStop false] := by
      cases hr : p.request <;> rw [hr] at hq <;> simp [MosaicRequest.isChunk] at hq <;> simp [fullPorts, rawPorts, hr]
    rw [e]
    have hf := (chunk_data hp hv hq).1
    rcases k with _ | _ | k
    · exact List.nodup_iff_count_le_one.1 (slice_nodup hf true) n
    · exact List.nodup_iff_count_le_one.1 (slice_nodup hf false) n
    · simp
  by_cases hj : p.request.isJump = true
  · obtain ⟨a, ca, l, z, e, hc, hz, he, hE, hx, hb, ha, hev, hch⟩ := jump_data hp hv hj
    have hem : e ∈ p.events := by rw [hev]; exact List.mem_singleton_self _
    cases hr : p.request with
    | bridge a ε =>
      cases o with
      | true => simp [fullPorts, rawPorts, hr]
      | false =>
        have e2 : fullPorts p false = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
          simp [fullPorts, hr, installed x p, MosaicPiece.inputs, hb, hev]
        rw [e2, List.count_eq_zero_of_not_mem]
        · exact Nat.zero_le _
        intro h2
        obtain ⟨⟨n', d'⟩, h9, rfl⟩ := List.mem_map.1 h2
        rw [List.getElem?_map] at h9
        cases hL : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
        | none => simp [hL] at h9
        | some L =>
          have hnL : (n', d') ∈ L.map fun a => (a.1, 0) := by rw [hL] at h9; exact h9
          obtain ⟨⟨n₁, d₀⟩, h3, h4⟩ := List.mem_map.1 hnL
          obtain rfl : n₁ = n' := congrArg Prod.fst h4
          obtain ⟨s, h5, h6, -⟩ := fresh_get (z := z) (k := k) (v := n₁) (d := d₀) (by rw [hL]; exact h3)
          rw [List.mem_append, not_or] at h6
          exact hn (taboo_gone hp hj hb hem (side_boundary hE.1 h5) h6.1 h6.2)
    | face a ε | chunk a ε t u =>
      cases o with
      | true => exact absurd ⟨rfl, by rw [hr]; rfl⟩ hq
      | false =>
        have e2 : fullPorts p false = [sideLabels z.frame .left, sideLabels z.frame .right] := by simp [fullPorts, rawPorts, hr, hb]
        rw [e2]; exact two hc hz (.inl hb)
    | _ => rw [hr] at hj; cases hj
  cases hr : p.request with
  | terminal a t =>
    cases o with
    | true => simp [fullPorts, rawPorts, hr]
    | false =>
      obtain ⟨-, hp'⟩ := piece_read hp
      rw [hr] at hp'
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.2.1
      have hz' : mosaicState x a p.first = some z := by rw [← hz, hp']; rfl
      obtain ⟨d₀, hc⟩ := caller_of_state (x := x) (n := a) (l := p.first) (by rw [hz']; rfl)
      obtain ⟨h1, h2⟩ := state_nodup hc hz'
      have h3 : n ≠ z.frame.active := fun h => hn (taboo_frame hp (.inr hz) (.inl h))
      have h4 : n ≠ z.frame.target := fun h => hn (taboo_frame hp (.inr hz) (.inr h))
      have e2 : fullPorts p false = p.inputs := by simp [fullPorts, rawPorts, hr]
      rw [e2]
      simp only [MosaicPiece.inputs, hr, hz]
      split_ifs
      · rcases k with _ | k
        · simp only [List.getElem?_cons_zero, Option.getD_some, List.zipIdx_map_fst]
          exact List.nodup_iff_count_le_one.1 h1 n
        · simp
      · rcases k with _ | _ | k
        · simp only [List.getElem?_cons_zero, Option.getD_some, List.zipIdx_map_fst]
          rw [List.cons_append, List.count_cons_of_ne (Ne.symm h3), List.count_append, List.count_reverse, List.count_eq_zero_of_not_mem (l := [z.frame.target]) (by simpa using h4)]
          exact List.nodup_iff_count_le_one.1 (h2 .left) n
        · exact side_count _ .right (h2 _) h3
        · simp
  | sweep => rw [hr] at hs; exact absurd rfl hs
  | bridge | face | chunk => rw [hr] at hj; exact absurd rfl hj
  | central t u =>
    cases o with
    | true => exact absurd ⟨rfl, by rw [hr]; rfl⟩ hq
    | false => simp [fullPorts, rawPorts, hr]
  | fresh => cases o <;> simp [fullPorts, rawPorts, hr]

end port
end CriticalFK.P1685
