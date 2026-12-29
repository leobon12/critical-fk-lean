import CriticalFK.P2118Modes
import CriticalFK.P1619Block
import CriticalFK.P865Affine

/-! P2118: the private seeds of the retained disks and of finitely many nuisance entries together: they are read through one injective
reindexing, and the chart reads none of them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2118
open I01 S03 P1404 P873 P872 P865 P564

variable {x : PalmSample} {P : ℝ} {c : FiniteChartCode} {m : MosaicMarks}

theorem entry_shape {i d} (h : nuisanceEntry c x P m i = some d) : (¬ ∃ g ∈ c.groups, i.unpair.1 ∈ g) ∧
    ∃ p, (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? = some p ∧ pieceEntry x p i.unpair.2 = some d := by
  rw [nuisanceEntry_eq] at h
  split_ifs at h with hg
  exact ⟨hg, Option.bind_eq_some_iff.1 h⟩

theorem terminal_cell {h j : ℕ} {p : MosaicPiece x} {a t} {d} (hp : (finiteMosaicPieces x P h m)[j]? = some p)
    (hr : p.request = .terminal a t) (hd : terminalEntry x p = some d) : p.terminalCell = some d.disk := by
  obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
  split_ifs at hd with h0
  · cases hd
    obtain ⟨z, hz, h1⟩ := Option.map_eq_some_iff.1 hD
    rw [hc] at h1
    have h1 : (if p.last = 0 ∧ d.fresh = true then z.disk else z.pointedDisk) = D := h1
    rw [ite_eq_left h0] at h1
    have hg := P1118.piece_get hp
    rw [hr] at hg hc
    have hz' : mosaicState x a p.last = some z := by rw [hg] at hz ⊢; exact hz
    have hc : mosaicCaller x a = some d := hc
    rw [h0.1, P874.requestState_zero hc] at hz'
    rw [hD, ← h1, ← Option.some.inj hz']
    rfl
  · cases hd; exact hD

theorem kept_terminal {h j : ℕ} {p : MosaicPiece x} {a t} {D} (hp : (finiteMosaicPieces x P h m)[j]? = some p)
    (hr : p.request = .terminal a t) (hD : p.terminalCell = some D) : Kept x P (mosaicRequests h) m j D := by
  have hq := P1118.piece_get hp
  obtain ⟨hf, hd⟩ := P1118.terminal_darts hp hr hD
  rw [hr] at hq
  have hp' := hp
  rw [pieces_get, pieceAt] at hp'
  obtain ⟨r0, h1, h2⟩ := Option.map_eq_some_iff.mp hp'
  obtain rfl : r0 = .terminal a t := by rw [← hr, ← h2, request_eq]
  obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.mp hD
  refine ⟨hf, _, h1, .inl ⟨a, t, z, rfl, ?_, ?_⟩⟩
  · rw [hq] at hz; exact hz
  · rw [hd]; unfold MosaicPiece.ownedDarts; rw [hr, hz]; rfl

theorem kept_sweep {h j : ℕ} {p : MosaicPiece x} {a t u} {k : ℕ} {e} (hj : (finiteMosaicPieces x P h m)[j]? = some p)
    (hr : p.request = .sweep a t u) (he : p.events[k]? = some e) : Kept x P (mosaicRequests h) m j e.child := by
  have hg := P1118.piece_get hj
  rw [hr] at hg
  rw [pieces_get, pieceAt] at hj
  obtain ⟨r0, h1, h2⟩ := Option.map_eq_some_iff.mp hj
  obtain rfl : r0 = .sweep a t u := by rw [← hr, ← h2, request_eq]
  have hev := P1118.sweep_event hg he
  refine ⟨P1118.child_fit hev, _, h1, .inr ⟨a, t, u, p.first + k, e, rfl, ?_, ?_, hev, rfl⟩⟩
  · rw [← hg]; omega
  · rw [← hg]
    have h3 : p.events.length ≤ p.last - p.first := by rw [hg]; exact List.length_take_le _ _
    have h4 := (List.getElem?_eq_some_iff.mp he).1
    omega

theorem sweep_entry {p : MosaicPiece x} {k d} (h : sweepEntry x p k = some d) :
    ∃ c e, mosaicCaller x p.request.address = some c ∧ p.events[k]? = some e ∧ d = detachedCaller x.2.1 c e := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨c, e, hc, he, (Option.some.inj h).symm⟩

/-- The disk of a nuisance entry is kept by its piece. -/
theorem entry_kept {h j k : ℕ} {p : MosaicPiece x} {d} (hp : (finiteMosaicPieces x P h m)[j]? = some p)
    (hd : pieceEntry x p k = some d) : Kept x P (mosaicRequests h) m j d.disk ∧ range d.disk.dart ⊆ p.ownedDarts := by
  unfold pieceEntry at hd
  split at hd
  · rename_i a t hr
    split_ifs at hd
    have hD := terminal_cell hp hr hd
    exact ⟨kept_terminal hp hr hD, (P1118.terminal_darts hp hr hD).2.le⟩
  · rename_i a t u hr
    have h1 := List.mem_mergeSort.1 (List.mem_of_getElem? hd)
    obtain ⟨n, -, hn⟩ := List.mem_filterMap.1 h1
    obtain ⟨c, e, -, he, rfl⟩ := sweep_entry hn
    rw [detached_disk]
    exact ⟨kept_sweep hp hr he, P1118.sweep_darts hr he⟩
  · cases hd

/-- Two entries of one piece have no common dart. -/
theorem entry_apart {h j k k' : ℕ} {p : MosaicPiece x} {d d'} (hp : (finiteMosaicPieces x P h m)[j]? = some p)
    (hd : pieceEntry x p k = some d) (hd' : pieceEntry x p k' = some d') (hk : k ≠ k') :
    Disjoint (range d.disk.dart) (range d'.disk.dart) := by
  unfold pieceEntry at hd hd'
  split at hd
  · rename_i a t hr
    simp only [hr] at hd'
    split_ifs at hd hd'; omega
  · rename_i a t u hr
    have hd' : (((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort
      (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[k']? = some d' := by simpa only [hr] using hd'
    have hg := P1118.piece_get hp
    rw [hr] at hg
    let R : FanCaller (ST1.representative x.2.1.1.1) → FanCaller (ST1.representative x.2.1.1.1) → Prop :=
      fun d d' => Disjoint (range d.disk.dart) (range d'.disk.dart)
    have h1 : ((List.range p.events.length).filterMap (sweepEntry x p)).Pairwise R := by
      rw [List.pairwise_filterMap]
      refine List.pairwise_lt_range.imp fun {n n'} hn b hb b' hb' => ?_
      obtain ⟨c, e, hc, he, rfl⟩ := sweep_entry hb
      obtain ⟨c', e', -, he', rfl⟩ := sweep_entry hb'
      have g1 := P1118.sweep_event hg he
      have g2 := P1118.sweep_event hg he'
      obtain ⟨c0, hc0⟩ := P1118.caller_of_trace g1
      change Disjoint (range (detachedCaller x.2.1 c e).disk.dart) (range (detachedCaller x.2.1 c' e').disk.dart)
      rw [detached_disk, detached_disk]
      exact (at_disj hc0 (show p.first + n ≠ p.first + n' by omega)).mono (child_at hc0 g1) (child_at hc0 g2)
    have h2 := (List.mergeSort_perm ((List.range p.events.length).filterMap (sweepEntry x p))
      (fun a b => a.disk.filling.1 ≥ b.disk.filling.1)).symm.pairwise h1 (fun h => Disjoint.symm h)
    obtain ⟨g1, rfl⟩ := List.getElem?_eq_some_iff.1 hd
    obtain ⟨g2, rfl⟩ := List.getElem?_eq_some_iff.1 hd'
    rcases Nat.lt_or_gt_of_ne hk with h | h
    · exact List.pairwise_iff_getElem.1 h2 _ _ g1 g2 h
    · exact (List.pairwise_iff_getElem.1 h2 _ _ g2 g1 h).symm
  · cases hd

/-- A retained disk lies in a piece of a group. -/
theorem block_owned (hx : c.Realized x P m) {b : Fin c.blocks} {i : ℕ} {D}
    (hD : P562.actualBlockDiskRepaired c b x P m i = some D) :
    ∃ j p, (∃ g ∈ c.groups, j ∈ g) ∧ (finiteMosaicPieces x P c.key.requests m)[j]? = some p ∧ range D.dart ⊆ p.ownedDarts := by
  obtain ⟨s, hs, hat⟩ := P1118.disk_place hx hD
  obtain ⟨d, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  split_ifs at hs <;> obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
  · obtain ⟨g, hg, j, hj, q, hq, hsw, hrj⟩ := P1619.sweep_group hx (P1118.layout_sweep (List.mem_of_getElem? hr))
    obtain ⟨p, e, hp, he, rfl⟩ := hat
    rw [hrj, sweep_value hq hsw] at hp
    obtain rfl := Option.some.inj hp
    refine ⟨j, _, ⟨g, hg, hj⟩, by rw [pieces_get, pieceAt, hq]; rfl, ?_⟩
    cases q <;> first | exact P1118.sweep_darts (request_eq _ _) he | cases hsw
  · obtain ⟨⟨g, hg, hj⟩, -⟩ := P1118.terminal_group hx (P1118.layout_terminal (List.mem_of_getElem? hr))
    obtain ⟨p, a, t, hp, hrq, hD'⟩ := hat
    exact ⟨r, p, ⟨g, List.mem_of_getElem? hg, hj⟩, hp, (P1118.terminal_darts hp hrq hD').2.le⟩

theorem owned_apart (hx : c.Realized x P m) {i j : ℕ} {p p'} (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some p)
    (hp' : (finiteMosaicPieces x P c.key.requests m)[j]? = some p') (h : i ≠ j) : Disjoint p.ownedDarts p'.ownedDarts := by
  have hd : PiecesDisjoint x P c.key.requests m := hx.1.2.2.2.2.2.2.2.2.1
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hp'
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact List.pairwise_iff_getElem.mp hd.1 _ _ h1 h2 h
  · exact (List.pairwise_iff_getElem.mp hd.1 _ _ h2 h1 h).symm

/-! The common index. -/

/-- The seeds of an entry without a tape of its own. -/
def unusedKey (c : FiniteChartCode) (i : ℕ) (q : SeedKey) : SeedKey :=
  (5,[Encodable.encode c,c.blocks,i,q.1.val,Encodable.encode q.2.1],q.2.2)

/-- The coordinate which the entry `i` reads, if its disk is `d`. -/
def entryKey (c : FiniteChartCode) (i : ℕ) (d : DiskCode) (q : SeedKey) : SeedKey :=
  match d.2.2 with
  | none => unusedKey c i q
  | some D => match joinedDisk D.filling.2 with
    | none => unusedKey c i q
    | some J => P1118.diskIndex D J q

/-- The disk of the entry `i`, with its map. -/
def entryCode (c : FiniteChartCode) (P : ℝ) (i : ℕ) (z : PalmSample × MosaicMarks) : DiskCode :=
  codeOf (fun x m => (nuisanceEntry c x P m i).map (·.disk)) z

abbrev Index (c : FiniteChartCode) (I : Finset ℕ) := P562.TapeIndex c ⊕ (I × SeedKey)

def joint (c : FiniteChartCode) (I : Finset ℕ) (l : P1118.DiskLists c) (e : I → DiskCode) : Index c I → SeedKey :=
  Sum.elim (P1118.listIndex c l) fun t => entryKey c t.1 (e t.1) t.2

theorem unused_injective {i i' : ℕ} {q q' : SeedKey} (h : unusedKey c i q = unusedKey c i' q') : i = i' ∧ q = q' := by
  simp only [unusedKey, Prod.mk.injEq, List.cons.injEq, true_and, and_true, Encodable.encode_inj, Fin.val_inj] at h
  exact ⟨h.1.1, Prod.ext h.1.2.1 (Prod.ext h.1.2.2 h.2)⟩

theorem entryKey_cases (c : FiniteChartCode) (i : ℕ) (o : Option (EmbeddedDisk (ST1.representative x.2.1.1.1))) (q : SeedKey) :
    entryKey c i ⟨x.1, x.2.1.1.1, o⟩ q = unusedKey c i q ∨ ∃ D J, o = some D ∧ joinedDisk D.filling.2 = some J ∧
      entryKey c i ⟨x.1, x.2.1.1.1, o⟩ q = P1118.diskIndex D J q := by
  cases o with
  | none => exact .inl rfl
  | some D =>
    cases hJ : joinedDisk D.filling.2 with
    | none => left; simp only [entryKey, hJ]
    | some J => right; exact ⟨D, J, rfl, hJ, by simp only [entryKey, hJ]⟩

variable {I : Finset ℕ}

theorem joint_injective (hc : c.Separable) (hx : c.Realized x P m) :
    Function.Injective (joint c I (P1118.listsOf c x P m) fun i => entryCode c P i (x,m)) := by
  refine Function.Injective.sumElim (P1118.listsOf_injective hc hc.2.2.1.2 hx) ?_ ?_
  · rintro ⟨⟨i, hi⟩, q⟩ ⟨⟨i', hi'⟩, q'⟩ h
    dsimp only at h
    have goal : i = i' ∧ q = q' := by
      rcases entryKey_cases (x := x) c i ((nuisanceEntry c x P m i).map (·.disk)) q with h1 | ⟨D, J, hD, hJ, h1⟩ <;>
        rcases entryKey_cases (x := x) c i' ((nuisanceEntry c x P m i').map (·.disk)) q' with h2 | ⟨E, K, hE, hK, h2⟩ <;>
        have h := h1.symm.trans (h.trans h2)
      · exact unused_injective h
      · exact absurd h.symm (P1118.diskIndex_rank _ _ _ _ _ _ _)
      · exact absurd h (P1118.diskIndex_rank _ _ _ _ _ _ _)
      · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hD
        obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hE
        obtain ⟨-, p, hp, hpd⟩ := entry_shape hd
        obtain ⟨-, p', hp', hpd'⟩ := entry_shape hd'
        obtain ⟨k1, o1⟩ := entry_kept hp hpd
        obtain ⟨k2, o2⟩ := entry_kept hp' hpd'
        by_cases hi : i = i'
        · subst hi
          obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
          obtain rfl : J = K := Option.some.inj (hJ.symm.trans hK)
          exact ⟨rfl, P1118.diskIndex_injective k1.1 (P1118.joined_exact hJ) h⟩
        · refine absurd h (P1118.diskIndex_separate k1.1 k2.1 (P1118.joined_pos hJ) (P1118.joined_pos hK) ?_ _ _)
          by_cases hj : i.unpair.1 = i'.unpair.1
          · rw [← hj] at hp'
            obtain rfl := Option.some.inj (hp.symm.trans hp')
            refine entry_apart hp hpd hpd' fun hk => hi ?_
            rw [← Nat.pair_unpair i, ← Nat.pair_unpair i', hj, hk]
          · exact (owned_apart hx hp hp' hj).mono o1 o2
    obtain ⟨rfl, rfl⟩ := goal
    rfl
  · rintro t ⟨⟨i, hi⟩, q⟩ h
    have h0 : P1118.listIndex c (P1118.listsOf c x P m) t =
        P1118.readKey c (M := ST1.representative x.2.1.1.1) (P562.actualBlockDiskRepaired c t.1 x P m t.2.1) t := by
      unfold P1118.listIndex
      rw [P1118.listsOf_get]; rfl
    rw [h0] at h
    dsimp only at h
    rcases P1118.readKey_cases c (P562.actualBlockDiskRepaired c t.1 x P m t.2.1) t with h1 | ⟨D, J, hD, hJ, h1⟩ <;>
      rcases entryKey_cases (x := x) c i ((nuisanceEntry c x P m i).map (·.disk)) q with h2 | ⟨E, K, hE, hK, h2⟩ <;>
      have h := h1.symm.trans (h.trans h2)
    · simp only [P1118.rankKey, unusedKey, Prod.mk.injEq, List.cons.injEq, true_and] at h
      have := t.1.isLt
      omega
    · exact absurd h.symm (P1118.diskIndex_rank _ _ _ _ _ _ _)
    · exact absurd h (P1118.diskIndex_rank _ _ _ _ _ _ _)
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hE
      obtain ⟨hg, p, hp, hpd⟩ := entry_shape hd
      obtain ⟨k1, o1⟩ := entry_kept hp hpd
      obtain ⟨s, -, hs⟩ := P1118.disk_place hx hD
      obtain ⟨j, p', hj, hp', o2⟩ := block_owned hx hD
      exact P1118.diskIndex_separate hs.fit k1.1 (P1118.joined_pos hJ) (P1118.joined_pos hK)
        ((owned_apart hx hp' hp fun hij => hg (hij ▸ hj)).mono o2 o1) _ _ h

/-- A private seed belongs to a rank or is the image of a local key of a kept disk. -/
theorem joint_key (hx : c.Realized x P m) {s : SeedKey}
    (hs : s ∈ range (joint c I (P1118.listsOf c x P m) fun i => entryCode c P i (x,m))) : s.1 = 5 ∨
      ∃ (i : ℕ) (D : _) (J : JoinedDisk D.filling.1 D.filling.2) (q : SeedKey), Kept x P (mosaicRequests c.key.requests) m i D ∧
        P1118.moved D J q = some s := by
  obtain ⟨t | ⟨⟨i, hi⟩, q⟩, hs⟩ := hs
  · exact private_key hx ⟨t, hs⟩
  · have hs : entryKey c i ⟨x.1, x.2.1.1.1, (nuisanceEntry c x P m i).map (·.disk)⟩ q = s := hs
    rcases entryKey_cases (x := x) c i ((nuisanceEntry c x P m i).map (·.disk)) q with h2 | ⟨E, K, hE, hK, h2⟩
    · exact .inl (congrArg Prod.fst (hs.symm.trans h2))
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hE
      obtain ⟨hg, p, hp, hpd⟩ := entry_shape hd
      have h3 := hs.symm.trans h2
      rw [h3]
      unfold P1118.diskIndex
      cases hm : P1118.moved d.disk K q with
      | none => exact .inl rfl
      | some v => exact .inr ⟨_, _, K, _, (entry_kept hp hpd).1, hm⟩

/-- **The chart reads none of the private seeds.** -/
theorem hidden_joint (h : Good c P x m) {u : Seeds}
    (hu : ∀ s ∉ range (joint c I (P1118.listsOf c x P m) fun i => entryCode c P i (x,m)), u s = P562.palmTape x s) :
    Hidden x P (mosaicRequests c.key.requests) m u ∧
      physicalDirection (P1302.setTape x u).2.1 x.2.2 = physicalDirection x.2.1 x.2.2 := by
  have A := alive_of h
  refine ⟨⟨h.2.2, fun {a l' i r} hN l hl w e hw he t h1 h2 h3 => ?_, fun {a l i r c'} hN hc ch hch j => ?_⟩, ?_⟩
  · refine (hu _ fun hs => ?_).symm
    rcases joint_key h.1 hs with h4 | ⟨i', D, J, q', hD, hm⟩
    · exact absurd h4 (show (0 : Fin 6) ≠ 5 by decide)
    · exact loop_out hD.1 (off_ring A hl hN he ⟨w, e, hw, he, h1, h3⟩ h2 hD) hm
  · refine hu _ fun hs => ?_
    rcases joint_key h.1 hs with h4 | ⟨i', D, J, q', hD, hm⟩
    · rcases hch with rfl | rfl
      · exact absurd h4 (show (1 : Fin 6) ≠ 5 by decide)
      · exact absurd h4 (show (2 : Fin 6) ≠ 5 by decide)
    · refine slot_out hc hD.1 (off_slot A hN ?_ hD) ?_ hm
      · simpa using hN.some A
      · rcases hch with rfl | rfl <;> decide
  · have : u (0,[],physicalLoopKey (ST1.representative x.2.1.1.1) x.2.2) = x.2.1.2 (0,[],physicalLoopKey (ST1.representative x.2.1.1.1) x.2.2) := by
      refine hu _ fun hs => ?_
      rcases joint_key h.1 hs with h4 | ⟨i', D, J, q', hD, hm⟩
      · exact absurd h4 (show (0 : Fin 6) ≠ 5 by decide)
      · exact loop_out hD.1 (kept_root A hD) hm
    change decide (u (0,[],physicalLoopKey (ST1.representative x.2.1.1.1) x.2.2) < 1/2) = decide (x.2.1.2 (0,[],physicalLoopKey (ST1.representative x.2.1.1.1) x.2.2) < 1/2)
    rw [this]

end CriticalFK.P2118
