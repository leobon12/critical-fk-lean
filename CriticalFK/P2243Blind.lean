import CriticalFK.P2243Reach

/-! P2243, Way B: `Blind`. A good chart and its raw key do not see where the first outer triangle of the central ring stands: every part of the key is read from corresponding pieces (`P1972.PcR`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2243
open I01 S03 S08 S48 P656 P659 P1404 P1972

variable {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

section
variable (T : Twin x y)

omit T in
theorem rel_filter (T : Twin x y) {l : List (MosaicPiece x)} {l' : List (MosaicPiece y)} (h : List.Forall₂ (PcR T.W) l l') (f : MosaicRequest → Bool) :
    List.Forall₂ (PcR T.W) (l.filter fun p => f p.request) (l'.filter fun p => f p.request) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.filter_cons, List.filter_cons, h.request]
    split_ifs
    · exact .cons h ih
    · exact ih

omit T in
/-- Equal readings of corresponding pieces. -/
theorem read_eq (T : Twin x y) {α : Type*} {o : Option (MosaicPiece x)} {o' : Option (MosaicPiece y)} (h : Option.Rel (PcR T.W) o o') (f : MosaicPiece x → α) (g : MosaicPiece y → α)
    (hfg : ∀ p p', PcR T.W p p' → g p' = f p) : o'.map g = o.map f := by
  cases h with
  | none => rfl
  | some h => exact congrArg some (hfg _ _ h)

theorem decoration_eq {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') : p'.events.map eventDecoration = p.events.map eventDecoration := by
  have := h.events
  generalize p.events = l at this ⊢
  generalize p'.events = l' at this ⊢
  induction this with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    congr 1
    unfold eventDecoration
    rw [h.step, h.child.choose]

theorem outer_eq {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') : p'.outerCount = p.outerCount := by
  unfold MosaicPiece.outerCount; rw [h.start, h.stop]

theorem side_eq {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') : p'.sideChange = p.sideChange := by
  have key : ∀ {o : Option (PeelState (Mp x))} {o' : Option (PeelState (Mp y))}, Option.Rel (StR T.W) o o' →
      (o'.map (·.frame.lengths)) = o.map (·.frame.lengths) := by
    intro o o' h
    cases h with
    | none => rfl
    | some h => exact congrArg some (by dsimp only; rw [h.rel.2, frameMap_lengths])
  unfold MosaicPiece.sideChange
  rw [key h.before, key h.after]

theorem runs_piece {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') (k : ℕ) :
    ((List.finRange p'.panel.length).filter fun j => p'.panel.baseIndex j = k).length =
      ((List.finRange p.panel.length).filter fun j => p.panel.baseIndex j = k).length := by
  by_cases hc : ∃ t u, p.request = .central t u
  · obtain ⟨t, u, hr⟩ := hc
    have e1 : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [hr]
    have e2 : p'.panel = centralPanel y := by unfold MosaicPiece.panel; rw [h.request, hr]
    rw [e1, e2]
    exact ring_count T.len T.base k
  · have := T.panel h fun t u hr => hc ⟨t, u, hr⟩
    exact ring_count this.len this.base k

omit T in
theorem reroot_filling {n n' : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated n'} (D : EmbeddedDisk M) (E : EmbeddedDisk N) (h : D.filling = E.filling) (i : ℕ) :
    (E.rerootAt i).filling = (D.rerootAt i).filling := by
  obtain ⟨F, f, t, b⟩ := D
  obtain ⟨G, g, u, c⟩ := E
  dsimp only at h
  subst h
  unfold EmbeddedDisk.rerootAt
  dsimp only
  split_ifs <;> rfl

theorem terminal_eq {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') : p'.terminalDisk = p.terminalDisk := by
  unfold MosaicPiece.terminalDisk MosaicPiece.terminalCell
  rw [h.last, h.request, T.fresh]
  have := h.after
  generalize p.after = o at this ⊢
  generalize p'.after = o' at this ⊢
  cases this with
  | none => rfl
  | @some z w hs =>
    simp only [Option.map_some]
    refine congrArg some ?_
    split_ifs
    · exact hs.rel.1.choose.symm
    · unfold PeelState.pointedDisk
      rw [hs.rel.1.boundary T.W.number, hs.rel.2]
      change (w.disk.rerootAt ((z.disk.boundary.map T.W.names).idxOf (T.W.names z.frame.active))).filling = _
      rw [idxOf_map_perm]
      exact reroot_filling _ _ hs.rel.1.choose _

omit T in
theorem source_eq (T : Twin x y) (a : S12.Address) : (mosaicCaller y a).map (·.sourceIndex) = (mosaicCaller x a).map (·.sourceIndex) := by
  have h := T.code a
  generalize mosaicCaller x a = o at h ⊢
  generalize mosaicCaller y a = o' at h ⊢
  cases h with
  | none => rfl
  | some h => exact congrArg some h.rel.source

theorem mark_eq {b : BirthMark} (h : Here T.W b.1) : birthMarkValue y b = birthMarkValue x b := by
  have h1 := source_eq T b.1
  have h2 := T.slot h
  obtain ⟨a, j⟩ := b
  obtain ⟨d, e, hd, he, -, -⟩ := h
  dsimp only at hd he h1 h2
  rw [hd, he] at h1
  unfold birthMarkValue
  dsimp only
  rw [hd, he]
  cases j with
  | zero => exact congrArg _ (Option.some.inj h1)
  | succ j =>
    have := h2 j
    rw [hd, he] at this
    exact congrArg (Nat.cast : ℕ → ℤ) this

omit T in
theorem mark_front {h : ℕ} {b : BirthMark} (hb : b ∈ chartMarkKeys x h) : ∃ r ∈ mosaicRequests h, ∃ j, b.1 = r.address.take j := by
  unfold chartMarkKeys at hb
  obtain ⟨r, hr, hb⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hb)
  have key : b ∈ callerMarkKeys x r.address := by
    split at hb
    · simp at hb
    · simp at hb
    · exact hb
  refine ⟨r, hr, ?_⟩
  have h1 : b.1 = poolBirth x r.address := by
    unfold callerMarkKeys at key
    rcases List.mem_cons.1 key with rfl | key
    · rfl
    · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 key); rfl
  rw [h1]
  unfold poolBirth
  split
  · exact ⟨r.address.length, by simp⟩
  · exact ⟨_, rfl⟩
end

theorem blind_of : Blind := by
  intro c _ P m x y hs hg
  obtain ⟨T⟩ := swap_twin hs
  have H : Reach T c.key.requests := Reach.of_good T (rooty_of hs.bit.1 hs.size) hg
  have hl := T.pieces (P := P) (m := m) H
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg
  have ry : c.Realized y P m := ⟨T.admissible H h1, (T.chart H h1.2.1 _).trans h2⟩
  refine ⟨⟨ry, ?_, hs.bit.2⟩, ?_⟩
  · intro p' hp' hsw
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp'
    obtain ⟨p, hp, hq⟩ := option_rel_right (forall₂_get hl n) hn
    obtain ⟨e, he, h0⟩ := h3 p (List.mem_of_getElem? hp) (hq.request ▸ hsw)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    have hr := forall₂_get hq.events k
    rw [hk] at hr
    cases hf : p'.events[k]? with
    | none => rw [hf] at hr; cases hr
    | some f =>
      rw [hf] at hr
      cases hr with
      | some hr => exact ⟨f, List.mem_of_getElem? hf, by rw [size_eq hr.child]; exact h0⟩
  have S : ∀ j, Option.Rel (PcR T.W) (pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j) (pieceWithSweep (finiteMosaicPieces y P c.key.requests m) j) :=
    fun j => forall₂_get (rel_filter T hl MosaicRequest.isSweep) j
  have C : ∀ j, Option.Rel (PcR T.W) (pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j) (pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j) :=
    fun j => forall₂_get (rel_filter T hl MosaicRequest.isChunk) j
  have sweeps : ∀ j, actualSweep y P c.key.requests m j = actualSweep x P c.key.requests m j := by
    intro j
    have hS := S j
    unfold actualSweep
    generalize pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j = o at hS ⊢
    generalize pieceWithSweep (finiteMosaicPieces y P c.key.requests m) j = o' at hS ⊢
    cases hS with
    | none => rfl
    | some h => exact decoration_eq T h
  have counts : ∀ j, (pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j).map (·.outerCount) =
      (pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount) := fun j => read_eq T (C j) _ _ fun p p' h => outer_eq T h
  have runs : ∀ j, actualChunkRuns y P c.key.requests m j = actualChunkRuns x P c.key.requests m j := by
    intro j
    have hC := C j
    unfold actualChunkRuns
    generalize pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j = o at hC ⊢
    generalize pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j = o' at hC ⊢
    cases hC with
    | none => rfl
    | some h =>
      dsimp only
      rw [outer_eq T h, h.start]
      exact List.map_congr_left fun k _ => by rw [runs_piece T h]
  have firsts : ∀ q, mosaicFirstValue y P c.key.requests m q = mosaicFirstValue x P c.key.requests m q := by
    intro q
    cases q with
    | outer j => simp only [mosaicFirstValue]; rw [read_eq T (C j) (fun p => (p.outerCount : ℤ)) (fun p => (p.outerCount : ℤ)) fun p p' h => by rw [outer_eq T h]]
    | bridge j =>
      have : (((finiteMosaicPieces y P c.key.requests m)[j]?).bind (·.events.head?)).map (·.step) =
          (((finiteMosaicPieces x P c.key.requests m)[j]?).bind (·.events.head?)).map (·.step) := by
        have h := forall₂_get hl j
        generalize (finiteMosaicPieces x P c.key.requests m)[j]? = o at h ⊢
        generalize (finiteMosaicPieces y P c.key.requests m)[j]? = o' at h ⊢
        cases h with
        | none => rfl
        | @some p p' h =>
          simp only [Option.bind_some]
          have := h.events
          generalize p.events = l at this ⊢
          generalize p'.events = l' at this ⊢
          cases this with
          | nil => rfl
          | cons h _ => exact congrArg some h.step
      simp only [mosaicFirstValue]
      rw [this]
    | freshMark b j =>
      simp only [mosaicFirstValue]
      have h := congrArg (Option.map (Nat.cast : ℕ → ℤ)) (source_eq T ((Encodable.decode (α := S12.Address) b).getD []))
      rw [Option.map_map, Option.map_map] at h
      exact congrArg (fun o => o.getD 0) h
    | sweepLeft j => simp only [mosaicFirstValue]; rw [read_eq T (S j) (fun p => p.sideChange.1) (fun p => p.sideChange.1) fun p p' h => by rw [side_eq T h]]
    | sweepRight j => simp only [mosaicFirstValue]; rw [read_eq T (S j) (fun p => p.sideChange.2) (fun p => p.sideChange.2) fun p p' h => by rw [side_eq T h]]
  have hY : (chartCoordinates c.key y P m).Y = (chartCoordinates c.key x P m).Y := by
    funext i
    have hmem : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
    simp only [chartCoordinates]
    split
    · rename_i a j h
      rw [h] at hmem
      rcases List.mem_append.1 hmem with h1 | h1
      · have := (List.mem_filter.1 h1).2; simp at this
      · obtain ⟨b, hb, h2'⟩ := List.mem_map.1 h1
        cases h2'
        rw [Encodable.encodek, Option.getD_some]
        have hv : c.key.marks = chartMarkKeys x c.key.requests := (congrArg (fun k => k.key.marks) h2).symm
        rw [hv] at hb
        obtain ⟨r, hr, j, hj⟩ := mark_front hb
        exact mark_eq T (hj ▸ H r hr j)
    · exact firsts _
  have he : (chartCoordinates c.key y P m).e = (chartCoordinates c.key x P m).e := by
    funext j
    rw [← P1117.chunk_discrepancy ry, ← P1117.chunk_discrepancy ⟨h1, h2⟩, runs, counts]
  have h5 : actualSweep y P c.key.requests m = actualSweep x P c.key.requests m := funext sweeps
  unfold rawChartKey
  refine Prod.ext (funext fun b => ?_) ?_
  · unfold actualBlockAtom
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · change P1921.rawOf c b (actualSweep y P c.key.requests m)
          (fun j => ((pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j).map (·.outerCount)).getD 0)
          (fun j => actualChunkRuns y P c.key.requests m j) = P1921.rawOf c b (actualSweep x P c.key.requests m)
          (fun j => ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0)
          (fun j => actualChunkRuns x P c.key.requests m j)
      rw [h5, show (fun j : Fin c.key.schema.chunks => ((pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j).map (·.outerCount)).getD 0) =
        fun j : Fin c.key.schema.chunks => ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0 from
          funext fun j => by rw [counts], show (fun j : Fin c.key.schema.chunks => actualChunkRuns y P c.key.requests m j) =
        fun j : Fin c.key.schema.chunks => actualChunkRuns x P c.key.requests m j from funext fun j => runs j]
    · rw [hY, he]
    · refine congrArg (fun o : Option S08.Filling => o.getD ⟨0, pointDisk⟩) ?_
      have h := forall₂_get hl (compiledLayout c b).terminals[i]
      generalize (finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[i]]? = o at h ⊢
      generalize (finiteMosaicPieces y P c.key.requests m)[(compiledLayout c b).terminals[i]]? = o' at h ⊢
      cases h with
      | none => rfl
      | some h => exact terminal_eq T h
  · rw [h5, hY, he]

end CriticalFK.P2243
