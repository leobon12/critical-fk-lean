import CriticalFK.P1619Axes

/-! P1619: the pieces of the blocks miss D, so their disks and their entries are the same in both maps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1619
open I01 P594 S03 P656 P1158 P1616

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

theorem filter_rank {α : Type*} (f : α → Bool) {l : List α} {j : ℕ} {a : α} (h : l[j]? = some a) (ha : f a = true) :
    (l.filter f)[((l.take j).filter f).length]? = some a := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs => rw [← List.take_append_drop j l]
  rw [List.filter_append, List.getElem?_append_right (by simp), List.take_left' (by simp; omega), Nat.sub_self,
    List.drop_eq_getElem_cons hj, List.filter_cons_of_pos ha]
  rfl

theorem sweep_group {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m)
    {b : Fin c.blocks} {i : ℕ} (h : SlotRowQuery.left i ∈ c.rows[b]) :
    ∃ g ∈ c.groups, ∃ j ∈ g, ∃ q, (mosaicRequests c.key.requests)[j]? = some q ∧ q.isSweep = true ∧
      i = sweepRank (mosaicRequests c.key.requests) j := by
  have hs := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs, List.length_map] using hb
  have he : c.rows[b] =
      ((c.groups[b.val]).flatMap (pieceRows c.key.requests) ++
        transportRows x P c.key.requests m (c.groups[b.val])).dedup := by
    simpa only [Fin.getElem_fin, List.getElem?_eq_getElem b.isLt, List.getElem?_map,
      List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] using
      congrArg (fun rows => rows[b.val]?) hs
  rw [he, List.mem_dedup, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    unfold pieceRows at h
    split at h
    case h_2 => simp at h
    case h_1 q hq =>
      refine ⟨_, List.getElem_mem hb, j, hj, q, hq, ?_⟩
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · split_ifs at h <;> simp at h
      · split_ifs at h with hs
        · exact ⟨hs, by simpa using h⟩
        · simp at h
      · split_ifs at h <;> simp at h
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    simp at h

/-- A disk of a block and its partner. -/
structure Same (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (E : ED x) (E' : ED x') : Prop where
  lift : DiskLift D D' ρ E E'
  apart : Disjoint (rg E) (rg D)
  loc : P659.Located E
  loc' : P659.Located E'
  inj : Function.Injective E.dart
  inj' : Function.Injective E'.dart

/-- An entry of a block and its partner. -/
def Entry (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (d : FC x) (d' : FC x') : Prop :=
  Pair D D' ρ d d' ∧ Disjoint (rg d.disk) (rg D)

section scene
variable {c : FiniteChartCode} {P : ℝ} {l : S12.Address} {m : MosaicMarks} (S : Scene c P l m x x' D D' ρ)
include S

theorem Scene.disjoint : PiecesDisjoint x P c.key.requests m := S.real.1.2.2.2.2.2.2.2.2.1

theorem Scene.owned {g : List ℕ} (hg : g ∈ c.groups) {j : ℕ} (hj : j ∈ g) {p : MosaicPiece x}
    (hp : (finiteMosaicPieces x P c.key.requests m)[j]? = some p) : Disjoint p.ownedDarts (rg D) := by
  obtain ⟨-, d, hd, -, i, p0, hp0, hi, hs⟩ := S.hole
  have hr : rg d.disk = rg D := S.disk.range hd
  have hij : i ≠ j := fun h => hi g hg (h ▸ hj)
  refine Disjoint.mono_right (hr.symm.subset.trans hs) ?_
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hp0
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (List.pairwise_iff_getElem.1 S.disjoint.1 _ _ h1 h2 h).symm
  · exact List.pairwise_iff_getElem.1 S.disjoint.1 _ _ h2 h1 h

/-- The attached disks of a sweep of a block miss D. -/
theorem Scene.sweep_apart {b : Fin c.blocks} {s : ℕ} (hs : s ∈ (compiledLayout c b).sweeps) {p : MosaicPiece x}
    (hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = some p) {e} (he : e ∈ p.events) :
    Disjoint (rg e.child) (rg D) := by
  obtain ⟨g, hg, j, hj, q, hq, hsw, rfl⟩ := sweep_group S.real (P1118.layout_sweep hs)
  have hreq : (finiteMosaicPieces x P c.key.requests m).map (·.request) = mosaicRequests c.key.requests := by
    unfold finiteMosaicPieces
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left fun a _ => ?_) (List.zipIdx_map_fst 0 _)
    exact P873.read_request ..
  have h1 : ((finiteMosaicPieces x P c.key.requests m)[j]?).map (·.request) = some q := by
    rw [← List.getElem?_map, hreq, hq]
  obtain ⟨p0, h2, h3⟩ := Option.map_eq_some_iff.1 h1
  have h4 := filter_rank (fun p : MosaicPiece x => p.request.isSweep) h2 (by rw [h3]; exact hsw)
  have h5 : (((finiteMosaicPieces x P c.key.requests m).take j).filter fun p => p.request.isSweep).length =
      sweepRank (mosaicRequests c.key.requests) j := by
    unfold sweepRank
    rw [← hreq, ← List.map_take, List.filter_map, List.length_map]
    rfl
  rw [h5] at h4
  obtain rfl : p0 = p := Option.some.inj (h4.symm.trans hp)
  obtain ⟨-, -, a, t, u, hr, -⟩ := P1118.sweep_piece hp
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
  exact (S.owned hg hj h2).mono_left (P1118.sweep_darts hr hk)

theorem Scene.sweep_entry {b : Fin c.blocks} {s : ℕ} (hs : s ∈ (compiledLayout c b).sweeps) (k : ℕ) :
    Option.Rel (Same D D' ρ)
      ((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s).bind fun p => (p.events[k]?).bind fun e => some e.child)
      ((pieceWithSweep (finiteMosaicPieces x' P c.key.requests m) s).bind fun p => (p.events[k]?).bind fun e => some e.child) ∧
    Option.Rel (Entry D D' ρ)
      ((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s).bind fun p => sweepEntry x p k)
      ((pieceWithSweep (finiteMosaicPieces x' P c.key.requests m) s).bind fun p => sweepEntry x' p k) := by
  obtain ⟨φ, hφ⟩ := S.out.names
  rcases rel_cases (sweep_lift (S.pieces hφ) s) with ⟨h1, h2⟩ | ⟨p, p', h1, h2, h⟩ <;> rw [h1, h2]
  · exact ⟨.none, .none⟩
  obtain ⟨hm, j, a, t, u, hr, hg⟩ := P1118.sweep_piece h1
  obtain ⟨hm', j', a', t', u', hr', hg'⟩ := P1118.sweep_piece h2
  have hrr := h.1.request
  rw [hr, hr'] at hrr
  cases hrr
  have hq : p.request ∈ mosaicRequests c.key.requests := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    unfold finiteMosaicPieces at hi
    rw [List.getElem?_map] at hi
    obtain ⟨⟨q, i⟩, hq, rfl⟩ := Option.map_eq_some_iff.1 hi
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i q).request = q from P873.read_request ..]
    exact List.fst_mem_of_mem_zipIdx (List.mem_of_getElem? hq)
  have hc := S.callers hq
  simp only [Option.bind_some, sweepEntry, bind, h.1.request]
  rw [hr] at hc ⊢
  rcases rel_cases (P659.forall₂_get h.1.events k) with ⟨h3, h4⟩ | ⟨e, e', h3, h4, he⟩ <;> rw [h3, h4]
  · refine ⟨.none, ?_⟩
    rcases rel_cases hc with ⟨h5, h6⟩ | ⟨g, g', h5, h6, -⟩ <;> rw [h5, h6] <;> exact .none
  · have t1 := P1118.sweep_event hg h3
    have t2 := P1118.sweep_event hg' h4
    rcases rel_cases hc with ⟨h5, h6⟩ | ⟨g, g', h5, h6, hn⟩
    · obtain ⟨y, hy⟩ := P1118.caller_of_trace t1
      rw [show mosaicCaller x a = none from h5] at hy; cases hy
    · rw [P874.requestTrace_eq (show mosaicCaller x a = some g from h5)] at t1
      rw [P874.requestTrace_eq (show mosaicCaller x' a = some g' from h6)] at t2
      have m1 := List.mem_of_getElem? t1
      have m2 := List.mem_of_getElem? t2
      have hd := S.sweep_apart hs h1 (List.mem_of_getElem? h3)
      have v1 := detached_valid (x := x.2.1) m1
      have v2 := detached_valid (x := x'.2.1) m2
      have l1 := P659.detached_located hn.pair.loc m1
      have l2 := P659.detached_located hn.pair.loc' m2
      have hp : Entry D D' ρ (detachedCaller x.2.1 g e) (detachedCaller x'.2.1 g' e') :=
        ⟨⟨detached_lift S.out S.tape hn.pair.lift hn.pair.valid hn.pair.loc hn.pair.loc' m1 m2 he, v1, v2, l1, l2⟩,
          by rw [P505.detachedCaller_disk]; exact hd⟩
      rw [h5, h6]
      refine ⟨.some ⟨he.child, hd, ?_, ?_, ?_, ?_⟩, .some hp⟩
      · rw [P505.detachedCaller_disk] at l1; exact l1
      · rw [P505.detachedCaller_disk] at l2; exact l2
      · have := v1.1; rw [P505.detachedCaller_disk] at this; exact this
      · have := v2.1; rw [P505.detachedCaller_disk] at this; exact this

/-- A terminal of a block, its disk, its entry and its sign. -/
theorem Scene.terminal {b : Fin c.blocks} {t : ℕ} (ht : t ∈ (compiledLayout c b).terminals) :
    Option.Rel (Same D D' ρ) (((finiteMosaicPieces x P c.key.requests m)[t]?).bind (·.terminalCell))
      (((finiteMosaicPieces x' P c.key.requests m)[t]?).bind (·.terminalCell)) ∧
    Option.Rel (Entry D D' ρ) (((finiteMosaicPieces x P c.key.requests m)[t]?).bind (terminalEntry x))
      (((finiteMosaicPieces x' P c.key.requests m)[t]?).bind (terminalEntry x')) ∧
    ((finiteMosaicPieces x' P c.key.requests m)[t]?).bind (terminalSign x') =
      ((finiteMosaicPieces x P c.key.requests m)[t]?).bind (terminalSign x) := by
  obtain ⟨φ, hφ⟩ := S.out.names
  obtain ⟨⟨g, hg, htg⟩, hrt⟩ := P1118.terminal_group S.real (P1118.layout_terminal ht)
  rcases rel_cases (P659.forall₂_get (S.pieces hφ) t) with ⟨h1, h2⟩ | ⟨p, p', h1, h2, h⟩ <;> rw [h1, h2]
  · exact ⟨.none, .none, rfl⟩
  have e1 := P1118.piece_get h1
  have e2 := P1118.piece_get h2
  have hq : (mosaicRequests c.key.requests)[t]? = some p.request := by
    unfold finiteMosaicPieces at h1
    rw [List.getElem?_map, List.getElem?_zipIdx] at h1
    obtain ⟨⟨q, i⟩, hq, hq'⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨q', hq1, hq2⟩ := Option.map_eq_some_iff.1 hq
    cases hq2
    rw [hq1, ← hq']
    exact congrArg some (P873.read_request ..).symm
  obtain ⟨a, u, hr⟩ : ∃ a u, p.request = .terminal a u := by
    unfold retainedTerminal at hrt
    rw [hq] at hrt
    cases hp : p.request <;> rw [hp] at hrt <;> first | exact ⟨_, _, rfl⟩ | cases hrt
  have hr' : p'.request = .terminal a u := h.1.request.trans hr
  have hown := S.owned (List.mem_of_getElem? hg) htg h1
  have hc := S.callers (List.mem_of_getElem? hq)
  have ha : p.after = mosaicState x a p.last := by rw [e1, hr]; rfl
  have ha' : p'.after = mosaicState x' a p'.last := by rw [e2, hr']; rfl
  obtain ⟨z, hz, hpos⟩ := S.disjoint.2.1 p (List.mem_of_getElem? h1) a u hr
  have hafter := h.1.after
  rw [hz] at hafter
  obtain ⟨z', hz', hzz⟩ : ∃ z', p'.after = some z' ∧ StLift D D' ρ φ z z' := by
    rcases rel_cases hafter with ⟨h3, -⟩ | ⟨y, y', h3, h4, h5⟩
    · cases h3
    · cases h3; exact ⟨y', h4, h5⟩
  have hs := ha.symm.trans hz
  have hs' := ha'.symm.trans hz'
  obtain ⟨gl, gi⟩ := P1291.state_good S.out.bit hs
  obtain ⟨gl', gi'⟩ := P1291.state_good S.out.bit' hs'
  obtain ⟨f, hf⟩ := P1118.caller_of_state hs
  rw [hr] at hc
  change Option.Rel (Near D D' ρ) (mosaicCaller x a) (mosaicCaller x' a) at hc
  rw [hf] at hc
  obtain ⟨f', hf', hn⟩ : ∃ f', mosaicCaller x' a = some f' ∧ Near D D' ρ f f' := by
    rcases rel_cases hc with ⟨h3, -⟩ | ⟨y, y', h3, h4, h5⟩
    · cases h3
    · cases h3; exact ⟨y', h4, h5⟩
  have hd : Disjoint (rg z.disk) (rg D) := by
    have : p.ownedDarts = rg z.disk := by unfold MosaicPiece.ownedDarts; rw [hr, hz]; rfl
    rwa [this] at hown
  have hidx : z'.disk.boundary.idxOf z'.frame.active = z.disk.boundary.idxOf z.frame.active := by
    rw [lab_map hφ hzz.disk.boundary, hzz.active hpos, P659.idxOf_map_perm]
  have hrel := P1615.lift_apart S.out hzz.disk hd
  have same : Same D D' ρ z.disk z'.disk := ⟨hzz.disk, hd, gl, gl', gi, gi'⟩
  have same2 : Same D D' ρ z.pointedDisk z'.pointedDisk := by
    unfold PeelState.pointedDisk
    rw [hidx]
    have hd2 : Disjoint (rg (z.disk.rerootAt (z.disk.boundary.idxOf z.frame.active))) (rg D) := by
      rw [show rg (z.disk.rerootAt (z.disk.boundary.idxOf z.frame.active)) = rg z.disk from P1118.rerootAt_range _ _]
      exact hd
    have k1 := P1291.rerootAt_located gl gi (z.disk.boundary.idxOf z.frame.active)
    have k2 := P1291.rerootAt_located gl' gi' (z.disk.boundary.idxOf z.frame.active)
    exact ⟨P1615.rel_lift S.out (reroot_rel hrel _) (by rw [reroot_blue, reroot_blue, hzz.disk.blue]) hd2,
      hd2, k1.1, k2.1, k1.2, k2.2⟩
  have c1 : p.terminalCell = some (if p.last = 0 ∧ f.fresh = true then z.disk else z.pointedDisk) := by
    unfold MosaicPiece.terminalCell; rw [hz, hr]
    simp only [MosaicRequest.address, hf, Option.map_some, Option.getD_some]
  have c2 : p'.terminalCell = some (if p.last = 0 ∧ f.fresh = true then z'.disk else z'.pointedDisk) := by
    unfold MosaicPiece.terminalCell; rw [hz', hr']
    simp only [MosaicRequest.address, hf', Option.map_some, Option.getD_some, h.1.last, hn.pair.lift.fresh]
  simp only [Option.bind_some]
  refine ⟨?_, ?_, ?_⟩
  · rw [c1, c2]
    split_ifs
    · exact .some same
    · exact .some same2
  · unfold terminalEntry
    rw [c1, c2, hr, hr']
    simp only [MosaicRequest.address, hf, hf', bind, Option.bind_some, h.1.last, hn.pair.lift.fresh]
    split_ifs with h0
    · have : z.disk = f.disk := by
        rw [h0.1, P874.requestState_zero hf] at hs
        cases hs; rfl
      exact .some ⟨hn.pair, by rw [← this]; exact hd⟩
    · have hp : 0 < z.pointedDisk.filling.1 := by unfold PeelState.pointedDisk; rw [reroot_per]; exact hpos
      have hpf : 0 < f.disk.filling.1 := by
        obtain ⟨-, hsub⟩ := P872.state_anti hf (Nat.zero_le _) (P874.requestState_zero hf) hs
        obtain ⟨y, hy⟩ := disk_nonempty hpos
        obtain ⟨b, -⟩ := hsub hy
        exact P490.pos_of_dart b
      refine .some ⟨⟨⟨same2.lift, rfl, rfl, rfl, hn.pair.lift.rim, ?_, fun _ => hn.pair.lift.pool hpf,
        fun h => absurd h hp.ne', rfl⟩, ⟨same2.inj, ?_, .inl hp⟩, ⟨same2.inj', ?_, .inl ?_⟩, same2.loc, same2.loc'⟩, same2.apart⟩
      · exact P1616.forall₂_filter hn.pair.lift.eligible fun _ _ h => P1616.mem_boundary hφ same2.lift h
      · exact fun v hv => of_decide_eq_true (List.mem_filter.1 hv).2
      · exact fun v hv => of_decide_eq_true (List.mem_filter.1 hv).2
      · exact same2.lift.per ▸ hp
  · unfold terminalSign
    rw [hr, hr']
    simp only [MosaicRequest.address, hf, hf', Option.map_some, hn.pair.lift.positive, hn.pair.lift.direction]

end scene

end CriticalFK.P1619
