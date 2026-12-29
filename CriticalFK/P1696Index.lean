import CriticalFK.P1696Soft
import CriticalFK.P1664Disks

/-! P1696: where the entries of a cut come from, for one realized chart. An index which is no terminal holds a disk which a sweep cut off, and
each large disk of a sweep has an index in a fixed finite set. The index of a terminal request is fixed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1696
open I01 P1163 P560

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

abbrev reqs (c : FiniteChartCode) := mosaicRequests c.key.requests
abbrev piece (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : MosaicPiece x :=
  readMosaicPiece x P (reqs c) m i r

theorem row_mem (hx : c.Realized x P m) {g : List ℕ} (hg : g ∈ c.groups) {i : ℕ} (hi : i ∈ g) {q : SlotRowQuery}
    (hq : q ∈ pieceRows c.key.requests i) : ∃ b : Fin c.blocks, q ∈ c.rows[b] := by
  have hs := P552.realized_rows c x P m hx
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hg
  have hb : n < c.rows.length := by rw [hs, List.length_map]; exact hn
  refine ⟨⟨n, hb⟩, ?_⟩
  have he : c.rows[n] = ((c.groups[n]).flatMap (pieceRows c.key.requests) ++
      transportRows x P c.key.requests m (c.groups[n])).dedup := by
    simpa only [List.getElem?_eq_getElem hb, List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some,
      Option.some.injEq] using congrArg (fun rows => rows[n]?) hs
  change q ∈ c.rows[n]
  rw [he, List.mem_dedup]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, hq⟩)

/-! Terminals. -/

theorem term_block (b : Fin c.blocks) {k i : ℕ} {n t} (hk : (compiledLayout c b).terminals[k]? = some i)
    (hr : (reqs c)[i]? = some (.terminal n t)) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    cutEntry c x P m (some b) k = terminalEntry x (piece c x P m i (.terminal n t)) := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hk
  have h0 : (blockDisks (actualBlockAtom c b x P m))[k]? = some ((actualBlockAtom c b x P m).2 ⟨k, hl⟩, (false, k, 0)) := by
    unfold blockDisks
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hl), List.getElem?_ofFn, dite_eq_left hl]
  have h1 := (List.getElem?_eq_some_iff.1 h0).1
  change blockEntry c b x P m k = _
  unfold blockEntry
  rw [ite_eq_right (not_le.2 h1)]
  have h2 : blockDiskAt (actualBlockAtom c b x P m) k = ((actualBlockAtom c b x P m).2 ⟨k, hl⟩, (false, k, 0)) := by
    unfold blockDiskAt; rw [h0]; rfl
  simp only [h2, Bool.false_eq_true, ite_false, hk, P1159.piece_at hr, Option.bind_eq_bind, Option.bind_some]

theorem term_none {i ι : ℕ} {n t} (hi : ι.unpair.1 = i) (h2 : ι.unpair.2 = 0) (hg : ∀ g ∈ c.groups, i ∉ g)
    (hr : (reqs c)[i]? = some (.terminal n t)) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    cutEntry c x P m none ι = terminalEntry x (piece c x P m i (.terminal n t)) := by
  change nuisanceEntry c x P m ι = _
  unfold nuisanceEntry
  dsimp only
  rw [hi, h2, ite_eq_right (by push Not; exact hg), P1159.piece_at hr]
  rfl

/-- A terminal index belongs to one terminal request. -/
theorem term_read (hx : c.Realized x P m) {b : Option (Fin c.blocks)} {ι : ℕ} (h : TermIndex c b ι) :
    ∃ i n t, (reqs c)[i]? = some (.terminal n t) ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal n t)) := by
  cases b with
  | some b =>
    have hk : (compiledLayout c b).terminals[ι]? = some ((compiledLayout c b).terminals[ι]'h) := List.getElem?_eq_getElem h
    obtain ⟨-, h1⟩ := P1118.terminal_group hx (P1118.layout_terminal (List.getElem_mem h))
    unfold retainedTerminal at h1
    split at h1
    · rename_i n t hr
      exact ⟨_, n, t, hr, term_block b hk hr⟩
    · cases h1
  | none =>
    obtain ⟨h2, hg, n, t, hr⟩ := h
    exact ⟨_, n, t, hr, term_none rfl h2 hg hr⟩

/-- Every terminal request has an index. -/
theorem term_spot (hx : c.Realized x P m) {i : ℕ} {n t} (hr : (reqs c)[i]? = some (.terminal n t)) :
    ∃ b ι, TermIndex c b ι ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal n t)) := by
  by_cases hg : ∃ g ∈ c.groups, i ∈ g
  · obtain ⟨g, hg, hi⟩ := hg
    obtain ⟨b, hb⟩ := row_mem hx hg hi (q := .terminal i) (by
      unfold pieceRows retainedTerminal; rw [hr]; simp [MosaicRequest.isChunk, MosaicRequest.isSweep])
    have h1 : i ∈ (compiledLayout c b).terminals := by
      simp only [compiledLayout, List.mem_dedup, List.mem_filterMap]
      exact ⟨_, hb, rfl⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    exact ⟨some b, k, (List.getElem?_eq_some_iff.1 hk).1, term_block b hk hr⟩
  · push Not at hg
    refine ⟨none, Nat.pair i 0, ⟨by simp, by simpa using hg, n, t, by simpa using hr⟩, term_none (by simp) (by simp) hg hr⟩

/-! Sweeps. -/

/-- The indices of the large disks which sweeps cut off. -/
def Spots (c : FiniteChartCode) (N : ℕ) : Set (Option (Fin c.blocks) × ℕ) :=
  (univ : Set (Option (Fin c.blocks))) ×ˢ (Iic ((Finset.univ.sup fun b : Fin c.blocks => (compiledLayout c b).terminals.length +
    (compiledLayout c b).sweeps.length * N)) ∪ (fun q : ℕ × ℕ => Nat.pair q.1 q.2) '' (Iio (reqs c).length ×ˢ Iio N))

theorem spots_finite (c : FiniteChartCode) (N : ℕ) : (Spots c N).Finite :=
  finite_univ.prod ((finite_Iic _).union (((finite_Iio _).prod (finite_Iio _)).image _))

theorem sweep_events {i : ℕ} {n t u} {ca} (hc : mosaicCaller x n = some ca) :
    (piece c x P m i (.sweep n t u)).events = ((callerTrace x.2.1 ca).drop (piece c x P m i (.sweep n t u)).first).take
      ((piece c x P m i (.sweep n t u)).last - (piece c x P m i (.sweep n t u)).first) := by
  rw [← P874.requestTrace_eq hc]; rfl

/-- **Every large disk of a sweep has an index.** -/
theorem sweep_spot (hx : c.Realized x P m) {i : ℕ} {n t u} (hr : (reqs c)[i]? = some (.sweep n t u)) {ca}
    (hc : mosaicCaller x n = some ca) {k : ℕ} {ev} (he : (callerTrace x.2.1 ca)[k]? = some ev)
    (h1 : (piece c x P m i (.sweep n t u)).first ≤ k) (h2 : k < (piece c x P m i (.sweep n t u)).last) {U : ℝ} {N : ℕ}
    (hU : U ≤ (ev.child.filling.1 : ℝ)) (hN : ∀ i n t u, (reqs c)[i]? = some (.sweep n t u) →
      (piece c x P m i (.sweep n t u)).events.countP (fun e => decide (U ≤ (e.child.filling.1 : ℝ))) ≤ N) :
    ∃ q ∈ Spots c N, ¬ TermIndex c q.1 q.2 ∧ cutEntry c x P m q.1 q.2 = some (detachedCaller x.2.1 ca ev) := by
  set p := piece c x P m i (.sweep n t u) with hp
  have hE : p.events[k - p.first]? = some ev := by
    rw [hp, sweep_events hc, ← hp, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1]
    exact he
  have hreq : p.request = .sweep n t u := by rw [hp]; exact P562.readMosaicPiece_request ..
  have hent : sweepEntry x p (k - p.first) = some (detachedCaller x.2.1 ca ev) := by
    unfold sweepEntry
    rw [hreq]
    change (mosaicCaller x n).bind _ = _
    rw [hc, Option.bind_some, hE]; rfl
  by_cases hg : ∃ g ∈ c.groups, i ∈ g
  · obtain ⟨g, hg, hi⟩ := hg
    obtain ⟨b, hb⟩ := row_mem hx hg hi (q := .left (sweepRank (reqs c) i)) (by
      unfold pieceRows; rw [hr]; simp [MosaicRequest.isChunk, MosaicRequest.isSweep])
    have h3 : sweepRank (reqs c) i ∈ (compiledLayout c b).sweeps := by
      simp only [compiledLayout, List.mem_dedup, List.mem_filterMap]
      exact ⟨_, hb, rfl⟩
    obtain ⟨s, hs, hs'⟩ := List.getElem_of_mem h3
    set a := actualBlockAtom c b x P m with ha
    have hpw : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (compiledLayout c b).sweeps[s] = some p := by
      rw [hs']; exact P1159.sweep_piece hr rfl
    have hlen : a.1.1.1.1 ⟨s, hs⟩ = p.events.length := P1664.entry_length (r := ⟨s, hs⟩) hpw
    have hk' : k - p.first < a.1.1.1.1 ⟨s, hs⟩ := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hE).1
    obtain ⟨e', he', hf⟩ := P1664.entry_event (r := ⟨s, hs⟩) hpw ⟨k - p.first, hk'⟩
    cases hE.symm.trans he'
    set D := P1664.entryOf a ⟨s, hs⟩ ⟨k - p.first, hk'⟩ with hD
    have hcount : (P967.sweepList a).countP (fun d => decide (U ≤ (d.1.1 : ℝ))) ≤ (compiledLayout c b).sweeps.length * N := by
      unfold P967.sweepList
      rw [List.countP_flatMap]
      refine (List.sum_le_length_nsmul _ N ?_).trans (by simp)
      intro w hw
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hw
      dsimp only [Function.comp]
      rcases P1291.sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h0 | ⟨i', n', t', u', hi', hall⟩
      · have h4 : a.1.1.1.1 r = 0 := by
          change (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[r]).length = 0
          have := h0 x P m
          simp only [Fin.getElem_fin] at this
          simp [actualSweep, this]
        refine (List.countP_le_length).trans ?_
        rw [List.length_ofFn, h4]; exact Nat.zero_le _
      · have h5 := hall x P m
        refine le_trans (le_of_eq ?_) (hN i' n' t' u' hi')
        have h6 : (List.ofFn fun k : Fin (a.1.1.1.1 r) => ((a.1.1.1.2 r k).2.2, (true, r.val, k.val))).map (fun d : BlockDisk => d.1) =
            (piece c x P m i' (.sweep n' t' u')).events.map fun e => e.child.filling := by
          refine List.ext_getElem? fun y => ?_
          have h7 := P1664.entry_length (r := r) h5
          rw [List.getElem?_map, List.getElem?_map, List.getElem?_ofFn]
          split_ifs with hy
          · obtain ⟨e, h8, h9⟩ := P1664.entry_event (r := r) h5 ⟨y, hy⟩
            rw [show (piece c x P m i' (.sweep n' t' u')).events[y]? = some e from h8]
            exact congrArg some h9
          · rw [List.getElem?_eq_none]; · rfl
            rw [← h7]; exact not_lt.1 hy
        have h8 := congrArg (List.countP fun F : S08.Filling => decide (U ≤ (F.1 : ℝ))) h6
        rw [List.countP_map, List.countP_map] at h8
        exact h8
    obtain ⟨r, hr1, hr2⟩ := rank_lt (fun d : BlockDisk => d.1.1) (P967.sweepList a) hcount (P1664.entry_mem a ⟨s, hs⟩ ⟨k - p.first, hk'⟩)
      (by rw [hf]; exact hU)
    have hT : (P967.terminalList a).length = (compiledLayout c b).terminals.length := by
      unfold P967.terminalList; rw [List.length_ofFn]
    set ι := (compiledLayout c b).terminals.length + r with hι
    have h0 : (blockDisks a)[ι]? = some D := by
      rw [P967.blockDisks_split, List.getElem?_append_right (by omega), hT, hι, Nat.add_sub_cancel_left]
      exact hr2
    refine ⟨(some b, ι), ⟨mem_univ _, .inl ?_⟩, fun h => ?_, ?_⟩
    · refine le_trans ?_ (Finset.le_sup (f := fun b : Fin c.blocks => (compiledLayout c b).terminals.length +
        (compiledLayout c b).sweeps.length * N) (Finset.mem_univ b))
      dsimp only; omega
    · change ι < (compiledLayout c b).terminals.length at h; omega
    · change blockEntry c b x P m ι = _
      unfold blockEntry
      rw [← ha, ite_eq_right (not_le.2 (List.getElem?_eq_some_iff.1 h0).1)]
      have h9 : blockDiskAt a ι = D := by unfold blockDiskAt; rw [h0]; rfl
      have h10 : (compiledLayout c b).sweeps[s]? = some (compiledLayout c b).sweeps[s] := List.getElem?_eq_getElem hs
      simp only [h9, hD, P1664.entryOf, ite_true, h10, hpw, Option.bind_eq_bind, Option.bind_some]
      exact hent
  · have hshape : (List.range p.events.length).filterMap (sweepEntry x p) = p.events.map (detachedCaller x.2.1 ca) := by
      rw [← P1665.filterMap_range]
      refine List.filterMap_congr fun k _ => ?_
      unfold sweepEntry
      rw [hreq]
      change (mosaicCaller x n).bind _ = _
      rw [hc]
      cases p.events[k]? <;> rfl
    obtain ⟨r, hr1, hr2⟩ := rank_lt (fun d : FanCaller (ST1.representative x.2.1.1.1) => d.disk.filling.1)
      (p.events.map (detachedCaller x.2.1 ca)) (δ := U) (N := N) (by
        rw [List.countP_map]
        refine le_trans (le_of_eq (List.countP_congr fun e _ => ?_)) (hN i n t u hr)
        simp only [Function.comp, P505.detachedCaller_disk])
      (List.mem_map_of_mem (List.mem_of_getElem? hE)) (by rw [P505.detachedCaller_disk]; exact hU)
    refine ⟨(none, Nat.pair i r), ⟨mem_univ _, .inr ⟨(i, r), ⟨(List.getElem?_eq_some_iff.1 hr).1, hr1⟩, rfl⟩⟩, ?_, ?_⟩
    · rintro ⟨-, -, a, t', h⟩
      simp only [Nat.unpair_pair] at h
      rw [show (mosaicRequests c.key.requests)[i]? = _ from hr] at h; cases h
    · change nuisanceEntry c x P m (Nat.pair i r) = _
      unfold nuisanceEntry
      simp only [Nat.unpair_pair]
      rw [ite_eq_right hg, P1159.piece_at hr]
      change (match p.request with
        | .terminal _ _ => if r = 0 then terminalEntry x p else none
        | .sweep _ _ _ => (((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort
            (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[r]?
        | _ => none) = _
      rw [hreq]
      dsimp only
      rw [hshape]
      exact hr2

/-- **An entry which is no terminal** was cut off by a step of a sweep. -/
theorem sweep_read {b : Option (Fin c.blocks)} {ι : ℕ} (h : ¬ TermIndex c b ι) {d} (hd : cutEntry c x P m b ι = some d) :
    ∃ (i : ℕ) (n : S12.Address) (t u : MosaicTime) (ca : _), (reqs c)[i]? = some (.sweep n t u) ∧ mosaicCaller x n = some ca ∧ d ∈ callerChildren x.2.1 ca := by
  have key : ∀ {i : ℕ} {n t u k}, (reqs c)[i]? = some (.sweep n t u) → sweepEntry x (piece c x P m i (.sweep n t u)) k = some d →
      ∃ (i : ℕ) (n : S12.Address) (t u : MosaicTime) (ca : _), (reqs c)[i]? = some (.sweep n t u) ∧ mosaicCaller x n = some ca ∧ d ∈ callerChildren x.2.1 ca := by
    intro i n t u k hr hd
    unfold sweepEntry at hd
    obtain ⟨ca, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain rfl := Option.some.inj hd
    have hc : mosaicCaller x n = some ca := hc
    have hmem := List.mem_of_getElem? (P1118.sweep_event rfl he)
    rw [P874.requestTrace_eq hc] at hmem
    refine ⟨i, n, t, u, ca, hr, hc, ?_⟩
    rw [callerChildren, List.mem_mergeSort]
    exact List.mem_append_left _ (List.mem_map_of_mem hmem)
  cases b with
  | some b =>
    change blockEntry c b x P m ι = some d at hd
    unfold blockEntry at hd
    split_ifs at hd with hi
    dsimp only at hd
    rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
    · exfalso
      have h1 : (compiledLayout c b).terminals.length ≤ ι := not_lt.1 h
      have h0 : (blockDisks (actualBlockAtom c b x P m))[ι]? = some (blockDiskAt (actualBlockAtom c b x P m) ι) := by
        unfold blockDiskAt; rw [List.getElem?_eq_getElem (not_le.1 hi)]; rfl
      rw [P967.blockDisks_split, List.getElem?_append_right (by unfold P967.terminalList; rw [List.length_ofFn]; exact h1)] at h0
      have h2 := List.mem_mergeSort.1 (List.mem_of_getElem? h0)
      rw [hrr] at h2
      obtain ⟨r', -, h2⟩ := List.mem_flatMap.1 h2
      obtain ⟨k', h2⟩ := List.mem_ofFn.1 h2
      simp at h2
    · rw [hrr] at hd
      have h1 : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] := List.getElem?_eq_getElem r.isLt
      simp only [ite_true, h1, Option.bind_eq_bind, Option.bind_some] at hd
      obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
      rcases P1291.sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h0 | ⟨i, n, t, u, hi', hall⟩
      · rw [h0] at hq; cases hq
      · obtain rfl := Option.some.inj ((hall x P m).symm.trans hq)
        exact key hi' hd
  | none =>
    change nuisanceEntry c x P m ι = some d at hd
    unfold nuisanceEntry at hd
    dsimp only at hd
    split at hd
    · cases hd
    rename_i hg
    push Not at hg
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨r, hr, rfl⟩ := P1159.piece_request hq
    rw [P562.readMosaicPiece_request] at hd
    cases r with
    | terminal n t =>
      dsimp only at hd
      split_ifs at hd with h0
      exact (h ⟨h0, hg, n, t, hr⟩).elim
    | sweep n t u =>
      have hm := List.mem_of_getElem? hd
      rw [List.mem_mergeSort] at hm
      obtain ⟨k', -, hd'⟩ := List.mem_filterMap.1 hm
      exact key hr hd'
    | fresh | bridge | face | chunk | central => cases hd

end CriticalFK.P1696
