import CriticalFK.P1688Born
import CriticalFK.P1685Slots

/-! P1688: two slots of the rim of a birth `b` which no list read above `b` tells apart are counted equally by every ring slice, and by every
coordinate of at most the rank of the marks of `b`, these marks excepted. One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1688
open I01 S08 S03 P799 P872 P873 P865 P1514 P875 P1686 P1343
open P880 (chunkSlots)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A caller of smaller depth with a common dart is above `b`. -/
theorem above_of {q : MosaicRequests} (S : Sit x P q m) (U : Unique x q) {b n : S12.Address} (B : Born x q b) (hn : Named q n) (hl : n.length < b.length)
    {v : ℕ} (h1 : ∃ d ∈ nameDarts x n, sideNumber d = v) (h2 : v ∈ rimOf x b) : n = b.take n.length := by
  obtain ⟨c, hc, -⟩ := B.birth
  have e : rimOf x b = c.disk.boundary := by unfold rimOf; rw [hc]; rfl
  rw [e] at h2
  obtain ⟨d, hd, hdv⟩ := P1647.slot_of h2
  obtain ⟨d', hd', hdv'⟩ := h1
  obtain rfl := P656.sideNumber_injective (hdv.trans hdv'.symm)
  rcases nest S (births_of S U) hn (named_of_occurs B.occurs) with h | ⟨s, h⟩ | ⟨s, h⟩ | h
  · exact absurd (congrArg List.length h) hl.ne
  · have h' : Under n b := .trans (.single ⟨s, rfl⟩) h
    exact h'.length.2.symm
  · have := h.length.1; rw [child_length] at this; omega
  · exact (Set.disjoint_left.mp h hd' (by rw [nameDarts_eq hc]; exact hd)).elim

/-- Two free slots on the rim of `b` which no list read above `b` tells apart. -/
structure Pair (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (b : S12.Address) (u v : ℕ) : Prop where
  left : u ∈ rimOf x b
  right : v ∈ rimOf x b
  freeL : ¬ P1630.Taboo c x P m u
  freeR : ¬ P1630.Taboo c x P m v
  same : ∀ i κ, i < (mosaicRequests c.key.requests).length → κ < 7 → Sees c.key.requests b i κ →
    (u ∈ slotsOf (finiteMosaicPieces x P c.key.requests m) i κ ↔ v ∈ slotsOf (finiteMosaicPieces x P c.key.requests m) i κ)

variable {c : FiniteChartCode} {b : S12.Address} {u v : ℕ}

theorem Pair.symm (h : Pair c x P m b u v) : Pair c x P m b v u :=
  ⟨h.right, h.left, h.freeR, h.freeL, fun i κ h1 h2 h3 => (h.same i κ h1 h2 h3).symm⟩

theorem slots_get {h i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (κ : ℕ) :
    slotsOf (finiteMosaicPieces x P h m) i κ = reads (readMosaicPiece x P (mosaicRequests h) m i r) κ := by
  unfold slotsOf; rw [pieces_get, pieceAt, hi]; rfl

theorem Pair.move (H : Pair c x P m b u v) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) {κ : ℕ} (hκ : κ < 7)
    (hs : (IsCentral r ∧ κ < 2) ∨ (r.address.length < b.length ∧ r.address = b.take r.address.length))
    (hu : u ∈ reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ) :
    v ∈ reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ := by
  have := H.same i κ (List.getElem?_eq_some_iff.1 hi).1 hκ ⟨r, hi, hs⟩
  rw [slots_get hi] at this
  exact this.1 hu

theorem ring_reads {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} (hr : isRing r = true) {w} (hw : (readMosaicPiece x P q m i r).after = some w) :
    reads (readMosaicPiece x P q m i r) 1 = sliceLabels (readMosaicPiece x P q m i r) false ∧ ∀ v, v ∈ reads (readMosaicPiece x P q m i r) 0 ↔
      v ∈ sliceLabels (readMosaicPiece x P q m i r) true ∧ v ∈ w.disk.boundary := by
  have hq : (readMosaicPiece x P q m i r).request = r := request_eq ..
  generalize readMosaicPiece x P q m i r = p at hq hw
  have hch : p.request.isChunk = true := by rw [hq]; exact (by cases r <;> first | rfl | cases hr)
  have ho : p.outputs = [(p.panel.interface p.outerStart p.outerStop true).filter (fun a => a.1 ∈ w.disk.boundary),
      p.panel.interface p.outerStart p.outerStop false] := by
    unfold MosaicPiece.outputs
    rw [hq, hw]
    cases r <;> first | rfl | cases hr
  unfold reads
  rw [ho]
  simp only [ite_eq_left hch]
  refine ⟨rfl, fun v => ?_⟩
  simp only [Nat.zero_lt_two, ite_true, List.getElem?_cons_zero, Option.getD_some, sliceLabels, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨a, h1, rfl⟩, h2⟩
  · rintro ⟨⟨a, h1, rfl⟩, h2⟩; exact ⟨a, ⟨h1, h2⟩, rfl⟩

theorem piece_at {h i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) :
    (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  rw [pieces_get, pieceAt, hi]; rfl

variable (hx : c.Realized x P m) (S : Sit x P (mosaicRequests c.key.requests) m) (B : Born x (mosaicRequests c.key.requests) b)
include hx S B

/-- One slice. -/
theorem slice_move (H : Pair c x P m b u v) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : r.isChunk = true)
    {o : Bool} (hu : u ∈ sliceLabels (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) o) :
    v ∈ sliceLabels (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) o := by
  have A := fine_of hx.1
  have U := unique_of hx.1
  have hv := A.valid i r hi
  set p := readMosaicPiece x P (mosaicRequests c.key.requests) m i r with hp
  have hq : p.request = r := request_eq ..
  have hch : p.request.isChunk = true := by rw [hq]; exact hr
  have rd : ∀ κ < 2, reads p κ = ((p.outputs[κ]?).getD []).map Prod.fst := fun κ hκ => by
    unfold reads; rw [ite_eq_left hch, ite_eq_left hκ]
  rcases isChunk_cases hr with hr' | ⟨t, t', rfl⟩
  swap
  · have out : ∀ o : Bool, reads p (if o then 0 else 1) = sliceLabels p o := by
      intro o
      rw [rd _ (by split_ifs <;> omega)]
      cases o <;> rfl
    rw [← out] at hu ⊢
    exact H.move hi (by split_ifs <;> omega) (.inl ⟨⟨t, t', rfl⟩, by split_ifs <;> omega⟩) hu
  have hR : RingLabel x r.address p.first u := chunk_label hr' hv hu
  have hocc := P1514.occurs_of hi (ring_jump hr').2
  obtain ⟨c0, l, z, e, side, runs, hc0, hz, he, hs, h1, -, hP, -⟩ := ring_data hr' hv
  obtain ⟨cb, hcb, -⟩ := B.birth
  have eb : rimOf x b = cb.disk.boundary := by unfold rimOf; rw [hcb]; rfl
  have hlt : r.address.length < b.length := by
    by_contra hle
    exact (off_birth U hocc (.inl B.occurs) hc0 hR hcb (not_lt.1 hle)).1 (eb ▸ H.left)
  have hab : r.address = b.take r.address.length := above_of S U B (named_of_occurs hocc) hlt
    (by obtain ⟨d, hd, h⟩ := hR.st; exact ⟨d, st_sub hc0 _ hd, h⟩) H.left
  obtain ⟨z1, e1, hz1, he1, hb1, hev1⟩ := jump_before hi (ring_jump hr').1 hv
  have hz1' : mosaicState x r.address l = some z1 := by rw [← h1]; exact hz1
  have he1' : (mosaicTrace x r.address)[l]? = some e1 := by rw [← h1]; exact he1
  cases hz.symm.trans hz1'
  cases he.symm.trans he1'
  obtain ⟨z2, hz2, hpe, -, -, hafter⟩ := step_data hc0 he
  cases hz.symm.trans hz2
  have hpa : p.after = some e.after := by
    obtain ⟨-, -, -, z3, e3, -, -, -, -, -, -, h4, h5, -⟩ := P1685.jump_data (piece_at hi) hv (by rw [hq]; exact (ring_jump hr').1)
    rw [hev1] at h5
    cases h5
    exact h4
  obtain ⟨R1, R0⟩ := ring_reads hr' hpa
  cases o with
  | false => rw [← R1] at hu ⊢; exact H.move hi (by decide) (.inr ⟨hlt, hab⟩) hu
  | true =>
    refine ((R0 v).1 (H.move hi (by decide) (.inr ⟨hlt, hab⟩) ((R0 u).2 ⟨hu, ?_⟩))).1
    by_contra hn
    refine H.freeL (.inl (.inl (.inr (.inl ⟨p, List.mem_of_getElem? (piece_at hi), by rw [hq]; exact (ring_jump hr').1, z, hb1, e,
      by rw [hev1]; exact List.mem_singleton_self _, List.mem_append_right _ hu, hn, ?_⟩))))
    have hu' := hu
    unfold sliceLabels at hu'
    rw [hP] at hu'
    exact P1683.outer_off hpe.1.1 hu'

/-- Every slice counts the two slots equally. -/
theorem slice_same (H : Pair c x P m b u v) (o : Bool) (j : ℕ) :
    ringCount c.key.requests x P m o j (Finsupp.single u 1) = ringCount c.key.requests x P m o j (Finsupp.single v 1) := by
  have A := fine_of hx.1
  unfold ringCount
  cases hp : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j with
  | none => rfl
  | some p =>
    obtain ⟨i, r, hi, hr, rfl⟩ := chunk_piece hp
    have nd : (sliceLabels (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) o).Nodup := slots_nodup (chunk_tidy hr (A.valid i r hi)) _ _ _
    dsimp only
    by_cases hu : u ∈ sliceLabels (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) o
    · rw [total_one nd hu, total_one nd (slice_move hx S B H hi hr hu)]
    · rw [total_none hu, total_none fun h => hu (slice_move hx S B H.symm hi hr h)]

/-- The weight is even. -/
theorem pair_even (H : Pair c x P m b u v) : Finsupp.single u 1 - Finsupp.single v 1 ∈ P1630.even c x P m := by
  refine ⟨fun t ht => ?_, fun j _ => ?_⟩
  · have h1 : u ≠ t := fun h => H.freeL (h ▸ ht)
    have h2 : v ≠ t := fun h => H.freeR (h ▸ ht)
    simp [h1, h2]
  · rw [map_sub, map_sub, slice_same hx S B H, slice_same hx S B H, sub_self, sub_self]

/-- **All other coordinates of at most the rank of the marks count the two slots equally.** -/
theorem key_same (H : Pair c x P m b u v) {k : S12.CoordinateKey} (hk : k ∈ c.key.schema.first)
    (ho : ∀ j, k ≠ .freshMark (Encodable.encode b) j) (hle : birthRank c.key.requests x P m k ≤ toLex (b.length + 1, 0)) :
    keyCount c.key.requests x P m k (Finsupp.single u 1) = keyCount c.key.requests x P m k (Finsupp.single v 1) := by
  have A := fine_of hx.1
  have U := unique_of hx.1
  -- a list of a piece above `b`
  have list : ∀ {i : ℕ} {r : MosaicRequest} {κ : ℕ}, (mosaicRequests c.key.requests)[i]? = some r → ¬ IsCentral r → κ < 7 → r.address.length < b.length →
      (∀ w ∈ reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ, ∃ d ∈ nameDarts x r.address, sideNumber d = w) →
      (reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ).Nodup →
      total (reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ) (Finsupp.single u 1) =
        total (reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ) (Finsupp.single v 1) := by
    intro i r κ hi hc hκ hlt hd nd
    have go : ∀ {u v}, Pair c x P m b u v → u ∈ reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ →
        v ∈ reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ := fun H hu =>
      H.move hi hκ (.inr ⟨hlt, above_of S U B (named_of_occurs (P1514.occurs_of hi hc)) hlt (hd _ hu) H.left⟩) hu
    by_cases hu : u ∈ reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) κ
    · rw [total_one nd hu, total_one nd (go H hu)]
    · rw [total_none hu, total_none fun h => hu (go H.symm h)]
  have sweep : ∀ (s : F14.Side) j, birthRank c.key.requests x P m (.sweepLeft j) ≤ toLex (b.length + 1, 0) →
      sideCount c.key.requests x P m s j (Finsupp.single u 1) = sideCount c.key.requests x P m s j (Finsupp.single v 1) := by
    intro s j hle
    unfold sideCount
    simp only [birthRank] at hle
    cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j with
    | none => rfl
    | some p =>
      rw [hp, Option.map_some, Option.getD_some, Prod.Lex.toLex_le_toLex] at hle
      obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_getElem? hp)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
      obtain ⟨r, hr', rfl⟩ := piece_get hi
      rw [request_eq] at h2 hle
      obtain ⟨a, t, t', rfl⟩ : ∃ a t u, r = .sweep a t u := by cases r <;> simp_all [MosaicRequest.isSweep]
      have hv := A.valid i _ hr'
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
      obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hv.2.2.1
      have s1 : mosaicState x a (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t t')).first = some z := hz
      have s2 : mosaicState x a (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t t')).last = some z' := hz'
      have hlt : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t t')).first < (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t t')).last :=
        hv.2.2.2.2.2.1
      have hab : a.length < b.length := by
        simp only [MosaicRequest.address] at hle
        rcases hle with h | h
        · omega
        · omega
      have hn : ¬ IsCentral (.sweep a t t') := by rintro ⟨_, _, h⟩; cases h
      have h0 : 0 < (mosaicTrace x a).length := by
        have := P1374.state_length (by rw [s2]; rfl)
        omega
      obtain ⟨d', hd'⟩ := P1118.caller_of_state s1
      have mem : ∀ {l w}, mosaicState x a l = some w → ∀ s, ∀ t ∈ w.frame.sideList s, ∃ d ∈ nameDarts x a, sideNumber d = t := by
        intro l w hw s t ht
        have hvw := P1647.valid_state hd' h0 hw
        obtain ⟨d, h1, h2⟩ := P1647.slot_of (P1312.frame_boundary hd' hw (P874.valid_pos hvw) (.inr (.inr ⟨s, ht⟩)))
        exact ⟨d, st_sub hd' l ⟨w, hw, h1⟩, h2⟩
      have rd : ∀ κ, reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t t')) κ = match κ with
          | 2 => z.frame.sideList .left | 3 => z.frame.sideList .right | 4 => z'.frame.sideList .left | 5 => z'.frame.sideList .right | _ => [] := by
        intro κ
        have hb : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t t')).before = some z := hz
        have ha : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t t')).after = some z' := hz'
        unfold reads
        rw [request_eq, hb, ha]
        rfl
      have n1 := fun s => (P1685.state_nodup hd' s1).2 s
      have n2 := fun s => (P1685.state_nodup hd' s2).2 s
      have q1 : total (z.frame.sideList s) (Finsupp.single u 1) = total (z.frame.sideList s) (Finsupp.single v 1) := by
        cases s with
        | left => have := list (κ := 2) hr' hn (by decide) hab (by rw [rd]; exact mem s1 .left) (by rw [rd]; exact n1 .left); rwa [rd] at this
        | right => have := list (κ := 3) hr' hn (by decide) hab (by rw [rd]; exact mem s1 .right) (by rw [rd]; exact n1 .right); rwa [rd] at this
      have q2 : total (z'.frame.sideList s) (Finsupp.single u 1) = total (z'.frame.sideList s) (Finsupp.single v 1) := by
        cases s with
        | left => have := list (κ := 4) hr' hn (by decide) hab (by rw [rd]; exact mem s2 .left) (by rw [rd]; exact n2 .left); rwa [rd] at this
        | right => have := list (κ := 5) hr' hn (by decide) hab (by rw [rd]; exact mem s2 .right) (by rw [rd]; exact n2 .right); rwa [rd] at this
      dsimp only
      rw [hz, hz', Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, LinearMap.sub_apply, LinearMap.sub_apply, q1, q2]
  cases k with
  | outer j => exact slice_same hx S B H true j
  | sweepLeft j => exact sweep .left j hle
  | sweepRight j => exact sweep .right j hle
  | bridge i =>
    obtain ⟨i', hi1, hi2⟩ := List.mem_iff_getElem.1 hk
    obtain ⟨n', a, ε, h1, h2⟩ := P876.bridge_key (c := c) (i := ⟨i', hi1⟩) (by
      show P553.coordinateFamily c.key.schema.first[i'] = 1
      rw [hi2]; rfl)
    have h1' : S12.CoordinateKey.bridge i = .bridge n' := hi2.symm.trans h1
    cases h1'
    have hv := A.valid i _ h2
    obtain ⟨e, s, j, he, hs, -, ht⟩ := bridge_kind hv
    obtain ⟨d', hd'⟩ := P1118.caller_of_trace ht
    obtain ⟨z, hz, hpe, -⟩ := step_data hd' ht
    have hg := piece_at (x := x) (P := P) (m := m) h2
    simp only [birthRank, hg, Option.map_some, Option.getD_some, request_eq, MosaicRequest.address, Prod.Lex.toLex_le_toLex] at hle
    have hab : a.length < b.length := by omega
    have rd : reads (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.bridge a ε)) 6 = e.child.boundary := by
      unfold reads
      rw [request_eq, he]
      simp [MosaicRequest.isChunk, MosaicRequest.isSweep, hs]
    have := list (κ := 6) h2 (by rintro ⟨_, _, h⟩; cases h) (by decide) hab (by
      rw [rd]
      intro w hw
      obtain ⟨d, h3, h4⟩ := P1647.slot_of hw
      obtain ⟨z', -, h5, -, h6, -⟩ := child_at hd' ht h3
      exact ⟨d, st_sub hd' _ ⟨z', h5, h6⟩, h4⟩) (by rw [rd]; exact P876.child_nodup hpe)
    rw [rd] at this
    simp only [keyCount, bridgeCount, hg, Option.bind_some, he, List.head?_cons, hs]
    exact this
  | freshMark b0 j =>
    have hmk : ∃ k ∈ c.key.marks, Encodable.encode k.1 = b0 ∧ k.2 = j := by
      rcases List.mem_append.1 hk with h | h
      · have := (List.mem_filter.1 h).2; simp at this
      · obtain ⟨k, hk', h⟩ := List.mem_map.1 h
        cases h; exact ⟨k, hk', rfl, rfl⟩
    obtain ⟨⟨a, j'⟩, hka, rfl, rfl⟩ := hmk
    have B' : Born x (mosaicRequests c.key.requests) a := mark_born hx hka
    have hne : b ≠ a := fun h => ho _ (by rw [h])
    simp only [birthRank, Encodable.encodek, Option.getD_some, Prod.Lex.toLex_le_toLex] at hle
    have hlen : a.length ≤ b.length := by omega
    have o1 := rims_apart S U B B' hne hlen H.left
    have o2 := rims_apart S U B B' hne hlen H.right
    simp only [keyCount, markCount, Encodable.encodek, Option.getD_some]
    obtain ⟨d', hd', ⟨D, pos, rfl⟩, -⟩ := B'.birth
    have ed : rimOf x a = D.boundary := by unfold rimOf; rw [hd']; rfl
    rw [ed] at o1 o2
    rw [hd']
    cases j' with
    | zero => exact (total_none fun h => o1 (List.mem_of_mem_take h)).trans (total_none fun h => o2 (List.mem_of_mem_take h)).symm
    | succ j' =>
      dsimp only
      cases (freshCaller x.2.1 D pos).targetAt x.2.1 j' with
      | none => rfl
      | some t =>
        exact (total_none fun h => o1 (List.mem_rotate.1 (List.mem_of_mem_take h))).trans
          (total_none fun h => o2 (List.mem_rotate.1 (List.mem_of_mem_take h))).symm

end CriticalFK.P1688
