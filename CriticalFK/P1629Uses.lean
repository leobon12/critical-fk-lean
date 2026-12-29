import CriticalFK.P1685

/-! P1629: which pieces USE a slot. A sweep uses the slots which it makes or removes, a slice its bases, a terminal its boundary. This is
sharper than `P1685.On` (the edge of the slot lies in the piece): an edge with both sides on one ring may touch other pieces. A
row counts a slot without a role only if a piece of its block uses it. Proofs copied from `P1685Ports`, `P1685Rows`. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1629
open I01 S03 ST1 S08 P872 P1312 P875 P1630
open P1685 hiding port_out port_in Good good_zero good_count side_good full_part branch_good row_good

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i : ℕ} {p : MosaicPiece x}

def Uses (p : MosaicPiece x) (v : ℕ) : Prop :=
  (p.request.isChunk = true ∧ ∃ o, v ∈ sliceLabels p o) ∨
  (p.request.isSweep = true ∧ ∃ z w, p.before = some z ∧ p.after = some w ∧ ¬ (v ∈ z.disk.boundary ↔ v ∈ w.disk.boundary)) ∨
  ∃ a t z, p.request = .terminal a t ∧ p.after = some z ∧ v ∈ z.disk.boundary

theorem uses_sweep (hs : p.request.isSweep = true) {z w} (hb : p.before = some z) (ha : p.after = some w) {v : ℕ}
    (h : ¬ (v ∈ z.disk.boundary ↔ v ∈ w.disk.boundary)) : Uses p v := .inr (.inl ⟨hs, z, w, hb, ha, h⟩)

section port
variable (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some p) (hv : p.Valid P (mosaicRequests c.key.requests) m)
include hp hv

/-- **Created interfaces.** -/
theorem port_out {k v d n d' : ℕ} (h1 : (v, d) ∈ (p.outputs[k]?).getD []) (h2 : (n, d') ∈ ((fullPorts p true)[k]?).getD [])
    (hd : d' ≤ d) (hn : ¬ Taboo c x P m n) : Uses p n := by
  by_cases hq : p.request.isChunk = true
  · -- the interfaces of a slice
    have e : fullPorts p true = [p.panel.interface p.outerStart p.outerStop true, p.panel.interface p.outerStart p.outerStop false] := by
      cases hr : p.request <;> rw [hr] at hq <;> simp [MosaicRequest.isChunk] at hq <;> simp [fullPorts, rawPorts, hr]
    rw [e] at h2
    rcases k with _ | _ | k
    · exact .inl ⟨hq, true, List.mem_map.2 ⟨_, h2, rfl⟩⟩
    · exact .inl ⟨hq, false, List.mem_map.2 ⟨_, h2, rfl⟩⟩
    · simp at h2
  by_cases hs : p.request.isSweep = true
  · obtain ⟨a, ca, l, r, z, w, hc, hlr, h0, hz, hw, hb, ha, ⟨t, u, hr⟩, -⟩ := sweep_data hp hv hs
    have H := fun v h => uses_sweep (v := v) hs hb ha h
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
    (hd : d' ≤ d) (hn : ¬ Taboo c x P m n) : Uses p n := by
  rw [installed] at h1
  by_cases hs : p.request.isSweep = true
  · obtain ⟨a, ca, l, r, z, w, hc, hlr, h0, hz, hw, hb, ha, ⟨t, u, hr⟩, -⟩ := sweep_data hp hv hs
    have H := fun v h => uses_sweep (v := v) hs hb ha h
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
    obtain ⟨d₀, hc⟩ := caller_of_state (x := x) (n := a) (l := p.first) (by rw [hz']; rfl)
    refine .inr (.inr ⟨a, t, z, hr, hz, ?_⟩)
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

end port

/-- The value on a slot is small, and the slot is used by a piece of the group. -/
def Good (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (g : List ℕ) (n : ℕ) (t : ℤ) : Prop :=
  (-2 ≤ t ∧ t ≤ 2) ∧ (t ≠ 0 → ∃ i ∈ g, ∃ p, (finiteMosaicPieces x P c.key.requests m)[i]? = some p ∧ Uses p n)

theorem good_zero (g : List ℕ) (n : ℕ) : Good c x P m g n 0 := ⟨by omega, fun h => absurd rfl h⟩

theorem good_count {g : List ℕ} {n k : ℕ} (hk : k ≤ 2) (h : 0 < k → ∃ i ∈ g, ∃ p, (finiteMosaicPieces x P c.key.requests m)[i]? = some p ∧ Uses p n) :
    Good c x P m g n k := ⟨by omega, fun h' => h (by omega)⟩

theorem total_one (l : List ℕ) (n : ℕ) : total l (Finsupp.single n 1) = l.count n := by
  rw [P876.total_single, mul_one]

variable (hx : c.Realized x P m)
include hx

theorem side_good {g : List ℕ} {i n : ℕ} {q : MosaicPiece x} (hi : i ∈ g) (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some q)
    (hq : q.request.isSweep = true) (hn : ¬ Taboo c x P m n) (s : F14.Side) :
    Good c x P m g n (sideCount c.key.requests x P m s (sweepRank (mosaicRequests c.key.requests) i) (Finsupp.single n 1)) := by
  obtain ⟨a, ca, l, r, z, w, hc, hlr, h0, hz, hw, hb, ha, -, -⟩ := sweep_data hp (hx.1.2.1 q (List.mem_of_getElem? hp)) hq
  have H := fun v h => uses_sweep (v := v) hq hb ha h
  have e : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (sweepRank (mosaicRequests c.key.requests) i) = some q :=
    piece_rank MosaicRequest.isSweep hp hq
  simp only [sideCount, e, ha, hb, Option.map_some, Option.getD_some, LinearMap.sub_apply, total_one]
  have vz := P1649.valid_state hc h0 hz
  have vw := P1649.valid_state hc h0 hw
  have c1 := List.nodup_iff_count_le_one.1 ((state_nodup hc hz).2 s) n
  have c2 := List.nodup_iff_count_le_one.1 ((state_nodup hc hw).2 s) n
  refine ⟨by omega, fun hne => ⟨i, hi, q, hp, H n fun hiff => hne ?_⟩⟩
  have key : n ∈ z.frame.sideList s ↔ n ∈ w.frame.sideList s := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
      have h1 := hiff.1 ((P1649.mem_boundary vz).2 (.inr (.inr ⟨s, k, hk⟩)))
      have h2 := stay hc h0 hlr.le hz hw hk h1 (fun h => hn (taboo_frame hp (.inr ha) (.inl h)))
        fun h => hn (taboo_frame hp (.inr ha) (.inr h))
      exact List.mem_of_getElem? (P1649.side_new hc h0 hlr.le hz hw hk h2)
    · intro h
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
      obtain ⟨h1, h2⟩ := P1649.side_old hc h0 hlr.le hz hw hk
      exact List.mem_of_getElem? (h2 (h1.1 (hiff.2 ((P1649.mem_boundary vw).2 (.inr (.inr ⟨s, k, hk⟩))))))
  by_cases h : n ∈ z.frame.sideList s
  · rw [List.count_eq_one_of_mem ((state_nodup hc hz).2 s) h, List.count_eq_one_of_mem ((state_nodup hc hw).2 s) (key.1 h)]
    rfl
  · rw [List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem fun h' => h (key.2 h')]
    rfl

theorem full_part {g : List ℕ} {n : ℕ} {s : BoundaryPort} (hs : s.1 ∈ g) (hn : ¬ Taboo c x P m n) {v d : ℕ}
    (hv : (v, d) ∈ P876.interface x P c.key.requests m s) (f : ℕ × ℕ → Bool) (hf : ∀ q, f q = true → q.2 ≤ d) :
    (((fullInterface c.key.requests x P m s).filter f).map Prod.fst).count n ≤ 1 ∧
      (0 < (((fullInterface c.key.requests x P m s).filter f).map Prod.fst).count n →
        ∃ i ∈ g, ∃ p, (finiteMosaicPieces x P c.key.requests m)[i]? = some p ∧ Uses p n) := by
  unfold P876.interface at hv
  unfold fullInterface
  cases hp : (finiteMosaicPieces x P c.key.requests m)[s.1]? with
  | none => rw [hp] at hv; simp at hv
  | some p =>
    rw [hp] at hv
    dsimp only at hv ⊢
    have hmem := List.mem_of_getElem? hp
    have hV := hx.1.2.1 p hmem
    refine ⟨((List.filter_sublist.map _).count_le n).trans (port_count hp hV s.2.1 hn), fun h => ⟨s.1, hs, p, hp, ?_⟩⟩
    obtain ⟨⟨n', d'⟩, h1, rfl⟩ := List.mem_map.1 (List.count_pos_iff.1 h)
    obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
    have h4 := hf _ h3
    cases ho : s.2.1 with
    | true =>
      rw [ho] at hv h2
      exact port_out hp hV hv h2 h4 hn
    | false =>
      rw [ho] at hv h2
      exact port_in hp hV (hx.1.2.2.2.2.2.2.2.2.1.2.1 p hmem) hv h2 h4 hn

theorem branch_good {g : List ℕ} {n : ℕ} {s t : BoundaryPort} (hs : s.1 ∈ g) (ht : t.1 ∈ g) (hn : ¬ Taboo c x P m n) (rev : Bool)
    (r : ℕ) : Good c x P m g n (branchCount c.key.requests x P m s t rev r (Finsupp.single n 1)) := by
  unfold branchCount
  cases hm : matched c.key.requests x P m s t rev r with
  | none => exact good_zero g n
  | some ab =>
    obtain ⟨⟨v, d⟩, w, d'⟩ := ab
    obtain ⟨⟨v₁, d₁⟩, h1, h2⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hm)
    obtain ⟨⟨w₁, d₁'⟩, h3, h4⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at h4
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h4
    have h3 := (List.mem_filter.1 h3).1
    obtain ⟨a1, a2⟩ := full_part hx ht hn h3 (fun q => decide (q.2 ≤ d₁')) fun q h => of_decide_eq_true h
    cases rev with
    | true =>
      obtain ⟨b1, b2⟩ := full_part hx hs hn h1 (fun q => decide (q.2 < d₁)) fun q h => (of_decide_eq_true h).le
      simp only [ite_true, LinearMap.add_apply, total_one]
      refine ⟨by omega, fun h => ?_⟩
      rcases Nat.eq_zero_or_pos (((fullInterface c.key.requests x P m t).filter fun q => decide (q.2 ≤ d₁')).map Prod.fst |>.count n) with h0 | h0
      · exact b2 (by omega)
      · exact a2 h0
    | false =>
      obtain ⟨b1, b2⟩ := full_part hx hs hn h1 (fun q => decide (q.2 ≤ d₁)) fun q h => of_decide_eq_true h
      simp only [Bool.false_eq_true, ite_false, LinearMap.add_apply, LinearMap.neg_apply, total_one]
      refine ⟨by omega, fun h => ?_⟩
      rcases Nat.eq_zero_or_pos (((fullInterface c.key.requests x P m t).filter fun q => decide (q.2 ≤ d₁')).map Prod.fst |>.count n) with h0 | h0
      · exact b2 (by omega)
      · exact a2 h0

/-- **Every row.** -/
theorem row_good (b : Fin c.blocks) (k : Fin (c.dim b)) {n : ℕ} (hn : ¬ Taboo c x P m n) :
    Good c x P m (c.groups[b.val]?.getD []) n (rowsCount c x P m (Finsupp.single n 1) b k) := by
  change Good c x P m _ n (countOf c.key.requests x P m c.rows[b][k] (Finsupp.single n 1))
  have hq : c.rows[b][k] ∈ c.rows[b] := List.getElem_mem k.isLt
  generalize c.rows[b][k] = q at hq
  rw [P878.group_rows hx b, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨a, ha, h⟩ := P878.pieceRows_cases hq
    obtain ⟨p, hp, rfl⟩ := P878.piece_exists (x := x) (P := P) (m := m) ha
    have hV := hx.1.2.1 p (List.mem_of_getElem? hp)
    rcases h with ⟨rfl, h⟩ | ⟨rfl | rfl, h⟩ | rfl
    · have e : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) (chunkRank (mosaicRequests c.key.requests) i) = some p :=
        piece_rank MosaicRequest.isChunk hp h
      simp only [countOf, queryCount, ringCount, e, total_one]
      have h1 := List.nodup_iff_count_le_one.1 (slice_nodup (chunk_data hp hV h).1 true) n
      exact good_count (by omega) fun h2 => ⟨i, hi, p, hp, .inl ⟨h, true, List.count_pos_iff.1 h2⟩⟩
    · exact side_good hx hi hp h hn .left
    · exact side_good hx hi hp h hn .right
    · have hp' : (finiteMosaicPieces x P c.key.requests m)[i]? = some p := hp
      simp only [countOf, queryCount, hp', Option.bind_some]
      cases hz : p.after with
      | none => exact good_zero _ n
      | some z =>
        simp only [Option.map_some, Option.getD_some, total_one]
        obtain ⟨a, t, hr⟩ : ∃ a t, p.request = .terminal a t := by
          unfold pieceRows retainedTerminal at hq
          rw [ha] at hq
          cases hr : p.request <;> rw [hr] at hq <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep] at hq ⊢
        obtain ⟨-, hr'⟩ := piece_read hp'
        rw [hr] at hr'
        have hz' : mosaicState x a p.first = some z := by rw [← hz, hr']; rfl
        obtain ⟨d, hc⟩ := caller_of_state (x := x) (n := a) (l := p.first) (by rw [hz']; rfl)
        have h1 := List.nodup_iff_count_le_one.1 (state_nodup hc hz').1 n
        refine good_count (by omega) fun h2 => ⟨i, hi, p, hp', ?_⟩
        have h3 := List.count_pos_iff.1 h2
        exact .inr (.inr ⟨a, t, z, hr, hz, h3⟩)
  · obtain ⟨s, hs, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨t, ht, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨r, -, hq⟩ := List.mem_flatMap.1 hq
    have H := branch_good hx (P878.port_group hs) (P878.port_group ht) hn
      (transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t)) r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact H

end CriticalFK.P1629
#print axioms CriticalFK.P1629.row_good
