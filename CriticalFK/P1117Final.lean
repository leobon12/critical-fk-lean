import CriticalFK.P1117Pieces
import CriticalFK.P562Plan
import CriticalFK.P553First

/-! P1117: the actual integers of a realized chart lie in the local and in the
completed fibres (`P562.Gap4`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace CriticalFK.P1117
open I01

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem mem_pieces {h : ℕ} {p : MosaicPiece x} (hp : p ∈ finiteMosaicPieces x P h m) :
    ∃ i r, p = readMosaicPiece x P (mosaicRequests h) m i r := by
  obtain ⟨⟨r, i⟩, -, rfl⟩ := List.mem_map.mp hp
  exact ⟨i, r, rfl⟩

theorem chunk_mem {h j : ℕ} {p : MosaicPiece x}
    (hj : pieceWithChunk (finiteMosaicPieces x P h m) j = some p) :
    p ∈ finiteMosaicPieces x P h m ∧ p.request.isChunk = true := by
  simpa using List.mem_filter.mp (List.mem_of_getElem? hj)

theorem sweep_mem {h j : ℕ} {p : MosaicPiece x}
    (hj : pieceWithSweep (finiteMosaicPieces x P h m) j = some p) :
    p ∈ finiteMosaicPieces x P h m ∧ p.request.isSweep = true := by
  simpa using List.mem_filter.mp (List.mem_of_getElem? hj)

theorem chunk_exists (h : ℕ) (j : Fin (mosaicSchema (mosaicRequests h)).chunks) :
    ∃ p, pieceWithChunk (finiteMosaicPieces x P h m) j = some p := by
  have e := congrArg (fun l => (l.filter MosaicRequest.isChunk).length)
    (P562.finiteMosaicPieces_requests x P h m)
  simp only [List.filter_map, List.length_map, Function.comp_def] at e
  have hj : j.val < ((mosaicRequests h).filter MosaicRequest.isChunk).length := j.isLt
  exact ⟨_, List.getElem?_eq_getElem (by rw [e]; exact hj)⟩

theorem sweep_exists (h i : ℕ) (hi : i < (mosaicSchema (mosaicRequests h)).sweeps) :
    ∃ p, pieceWithSweep (finiteMosaicPieces x P h m) i = some p := by
  have e := P562.sweep_count x P h m
  exact ⟨_, List.getElem?_eq_getElem (by rw [e]; exact hi)⟩

/-- Runs minus outer count is the coordinate `e` of the chunk. -/
theorem chunk_discrepancy (hx : c.Realized x P m) (j : Fin c.key.schema.chunks) :
    ((actualChunkRuns x P c.key.requests m j).sum : ℤ) -
      (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map
        (·.outerCount)).getD 0 : ℕ) = (chartCoordinates c.key x P m).e j := by
  obtain ⟨p, hp⟩ := chunk_exists (x := x) (P := P) (m := m) c.key.requests j
  obtain ⟨hm, hr⟩ := chunk_mem hp
  have hv := hx.1.2.1 p hm
  obtain ⟨i, r, rfl⟩ := mem_pieces hm
  have hr' : r.isChunk = true := by simpa only [P562.readMosaicPiece_request] using hr
  have h1 := chunk_runs hr' hv
  have h2 : actualChunkRuns x P c.key.requests m j =
      pieceRuns (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) := by
    unfold actualChunkRuns
    rw [hp]
    rfl
  have h3 : (chartCoordinates c.key x P m).e j =
      (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map
        (·.innerCount)).getD 0 : ℕ) -
      (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map
        (·.outerCount)).getD 0 : ℕ) := by
    change ((Option.map _ _).getD 0 : ℤ) - ((Option.map _ _).getD 0 : ℤ) = _
    rw [hp]
    rfl
  rw [h2, h3, hp]
  simp only [Option.map_some, Option.getD_some, h1]

/-- The endpoint of a retained or nuisance word is the side change of its piece. -/
theorem sweep_endpoint (hx : c.Realized x P m) {i : ℕ} {p : MosaicPiece x}
    (hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) i = some p) :
    wordEndpoint ((actualSweep x P c.key.requests m i).map Prod.fst) = p.sideChange := by
  obtain ⟨hm, hr⟩ := sweep_mem hp
  have hv := hx.1.2.1 p hm
  obtain ⟨n, r, rfl⟩ := mem_pieces hm
  have hr' : r.isSweep = true := by simpa only [P562.readMosaicPiece_request] using hr
  unfold actualSweep
  rw [hp]
  exact sweep_change hr' hv

theorem mem_chunks (b : Fin c.blocks) (j : Fin c.key.schema.chunks) :
    j ∈ (compiledLayout c b).chunks ↔ j ∈ c.localChunks b := by
  simp [compiledLayout]

theorem local_discrepancy (hx : c.Realized x P m) (b : Fin c.blocks)
    (j : Fin c.key.schema.chunks) :
    localDiscrepancy (compiledLayout c b) (actualBlockAtom c b x P m).1.1 j =
      if j ∈ c.localChunks b then (chartCoordinates c.key x P m).e j else 0 := by
  have h1 : localDiscrepancy (compiledLayout c b) (actualBlockAtom c b x P m).1.1 j =
      ∑ i : Fin (compiledLayout c b).chunks.length,
        (fun t => if t = j then (chartCoordinates c.key x P m).e t else 0)
          ((compiledLayout c b).chunks[i]) := by
    unfold localDiscrepancy
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    refine if_congr Iff.rfl ?_ rfl
    exact chunk_discrepancy hx _
  have hn : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
  have h2 := List.sum_toFinset
    (fun t => if t = j then (chartCoordinates c.key x P m).e t else 0) hn
  rw [h1]
  refine (Fin.sum_univ_fun_getElem (compiledLayout c b).chunks
    (fun t => if t = j then (chartCoordinates c.key x P m).e t else 0)).trans ?_
  rw [← h2, Finset.sum_ite_eq']
  simp only [List.mem_toFinset, mem_chunks]

/-- One chunk cannot be retained by two blocks of a separable chart. -/
theorem chunk_owner (hc : c.Separable) {b b' : Fin c.blocks} {j : Fin c.key.schema.chunks}
    (h : j ∈ c.localChunks b) (h' : j ∈ c.localChunks b') : b = b' := by
  by_contra hb
  have h1 : SlotRowQuery.outer j.val ∈ c.rows[b] := (Finset.mem_filter.mp h).2
  have h2 : SlotRowQuery.outer j.val ∈ c.rows[b'] := (Finset.mem_filter.mp h').2
  obtain ⟨i, hi, hq⟩ := List.getElem_of_mem h1
  obtain ⟨i', hi', hq'⟩ := List.getElem_of_mem h2
  have hk := P553.retained_key_mem c hc.1 b _ h1 rfl
  obtain ⟨k, hk, hkey⟩ := List.getElem_of_mem hk
  let M := (compiledProgram c).compile.M
  have e1 : ∀ y, M y b ⟨i,hi⟩ = (compiledRow c (.outer j.val)).compile.first y := by
    intro y; rw [← hq]; rfl
  have e2 : ∀ y, M y b' ⟨i',hi'⟩ = (compiledRow c (.outer j.val)).compile.first y := by
    intro y; rw [← hq']; rfl
  have e3 : (compiledRow c (.outer j.val)).compile =
      (S12.SlotExpression.first ⟨k,hk⟩).compile := by
    have h0 : c.rows[b][(⟨i,hi⟩ : Fin (c.dim b))] = .outer j.val := hq
    have := P553.retained_compiled c hc.1 b ⟨i,hi⟩ (by rw [h0]; rfl)
      ⟨k,hk⟩ (by rw [h0]; exact hkey)
    rw [h0] at this
    exact this
  let y : F07.IntVec c.key.schema.first.length := fun _ => 1
  have hv : (fun a => if a = b then M y a else 0) ∈ LinearMap.range M := by
    rw [hc.2.1]
    intro a _
    by_cases ha : a = b
    · simp only [ite_eq_left ha]; exact ⟨y, rfl⟩
    · simp only [ite_eq_right ha]; exact Submodule.zero_mem _
  obtain ⟨y', hy⟩ := hv
  have f1 := congrFun (congrFun hy b) ⟨i,hi⟩
  have f2 := congrFun (congrFun hy b') ⟨i',hi'⟩
  simp only [ite_true, ite_eq_right (Ne.symm hb)] at f1 f2
  rw [e1, e1] at f1
  rw [e2] at f2
  rw [f1, e3] at f2
  exact one_ne_zero (α := ℤ) f2

/-- The rows of the program are the compiled affine rows. -/
theorem eval_eq (Y e) (b : Fin c.blocks) :
    (compiledProgram c).eval Y e b = (compiledProgram c).compile.M Y b +
      (compiledProgram c).compile.C e b + (compiledProgram c).compile.c b := by
  funext i
  exact (S12.compile_eval ((compiledProgram c).row b i) Y e).symm

theorem columns_absorbed (hc : c.Separable) (b : Fin c.blocks) (f : F07.IntVec c.key.schema.chunks)
    (hf : ∀ a ∈ c.localChunks b, f a = 0) :
    (compiledProgram c).compile.C f b ∈ (compiledProgram c).compile.lattice b := by
  have h : f = ∑ a, f a • (Pi.single a 1 : F07.IntVec c.key.schema.chunks) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_smul, Pi.smul_apply]
  by_cases ha : a ∈ c.localChunks b
  · rw [hf a ha, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hc.2.2.2 b a ha)

theorem endpoint_word {n : ℕ} (w : Fin n → S08.RawMove) :
    S12.integerEndpoint w = wordEndpoint (List.ofFn w) := by
  induction n with
  | zero => simp [S12.integerEndpoint, wordEndpoint]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, wordEndpoint_cons, ← ih]
    unfold S12.integerEndpoint
    rw [Fin.sum_univ_succ]
    congr 1
    rcases w 0 with ⟨s, z⟩
    cases s <;> simp [wordEndpoint]

theorem raw_endpoint (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length) :
    rawEndpoint (actualBlockAtom c b x P m).1.1 i =
      wordEndpoint ((actualSweep x P c.key.requests m
        (compiledLayout c b).sweeps[i]).map Prod.fst) := by
  unfold rawEndpoint
  rw [endpoint_word, ← List.ofFn_getElem_eq_map]
  rfl

/-- The retained coordinates of the raw stage are the observed integers. -/
theorem retained_row (hx : c.Realized x P m) (b : Fin c.blocks) (q : SlotRowQuery) (o z : ℤ)
    (hv : slotRowValue c.key x P m q = some o)
    (hz : localRetainedRow (compiledLayout c b) (actualBlockAtom c b x P m).1.1 q.kind = some z) :
    o = z := by
  cases q with
  | outer j =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hz
    have hj : (compiledLayout c b).chunks[i].val = j := by simpa using List.find?_some hi
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
    change _ = ((((pieceWithChunk (finiteMosaicPieces x P c.key.requests m)
        (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0 : ℕ) : ℤ)
    rw [hj, hp]
    rfl
  | left j =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hz
    have hj : (compiledLayout c b).sweeps[i] = j := by simpa using List.find?_some hi
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [raw_endpoint, hj, sweep_endpoint hx hp]
  | right j =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hz
    have hj : (compiledLayout c b).sweeps[i] = j := by simpa using List.find?_some hi
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [raw_endpoint, hj, sweep_endpoint hx hp]
  | terminal | transport | threshold => simp [SlotRowQuery.kind, localRetainedRow] at hz

theorem local_fiber (hc : c.Separable) (hx : c.Realized x P m) (b : Fin c.blocks) :
    (actualBlockAtom c b x P m).1.2 ∈ localReferenceFiber (compiledProgram c).compile b
      (compiledLayout c b) (actualBlockAtom c b x P m).1.1 := by
  constructor
  · rw [actualBlockAtom_completion, eval_eq]
    set d := localDiscrepancy (compiledLayout c b) (actualBlockAtom c b x P m).1.1 with hd
    set C := (compiledProgram c).compile.C
    have h : ∀ (u v w t : F07.IntVec (c.dim b)), u + v + w - (t + w) = u + (v - t) := by
      intro u v w t; abel
    rw [h, ← Pi.sub_apply, ← map_sub]
    refine Submodule.add_mem _ ⟨_, rfl⟩ (columns_absorbed hc b _ fun a ha => ?_)
    rw [Pi.sub_apply, hd, local_discrepancy hx, ite_eq_left ha, sub_self]
  · intro i z hz
    exact retained_row hx b c.rows[b][i] _ z (compiledProgram_exact c hc.1 x P m hx b i) hz

theorem kind_terminal {q : SlotRowQuery} {t : ℕ} (h : q.kind = .terminalSize t) :
    q = .terminal t := by
  cases q <;> simp_all [SlotRowQuery.kind]

theorem terminal_degree (hc : c.Separable) (hx : c.Realized x P m) (b : Fin c.blocks)
    (i : Fin (compiledLayout c b).terminals.length) :
    terminalDegree (compiledProgram c).compile b (actualBlockAtom c b x P m).1.2
      (compiledLayout c b).terminals[i] = some ((actualBlockAtom c b x P m).2 i).1 := by
  have hm : SlotRowQuery.terminal (compiledLayout c b).terminals[i] ∈ c.rows[b] := by
    have := List.getElem_mem i.isLt
    simp only [compiledLayout, List.mem_dedup, List.mem_filterMap] at this
    obtain ⟨q, hq, h⟩ := this
    cases q <;> simp only [reduceCtorEq, Option.some.injEq] at h
    rw [show (compiledLayout c b).terminals[i] = _ from h.symm]
    exact hq
  have hd : ((actualBlockAtom c b x P m).2 i) =
      (((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[i]]?).bind
        (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩ := rfl
  rw [hd]
  generalize (compiledLayout c b).terminals[i] = t at hm ⊢
  obtain ⟨k, hk, hq⟩ := List.getElem_of_mem hm
  have hu : ∃! i, (compiledProgram c).compile.rowKind b i = .terminalSize t := by
    refine ⟨⟨k,hk⟩, ?_, fun a ha => ?_⟩
    · change (c.rows[b][k]).kind = _; rw [hq]; rfl
    · have := kind_terminal (q := c.rows[b][a]) ha
      apply Fin.ext
      exact (P553.rows_nodup c hc.1 b).getElem_inj_iff.mp (this.trans hq.symm)
  have ho := compiledProgram_exact c hc.1 x P m hx b hu.exists.choose
  rw [kind_terminal (q := c.rows[b][hu.exists.choose]) hu.exists.choose_spec] at ho
  obtain ⟨D, hD, ho⟩ := Option.map_eq_some_iff.mp ho
  unfold terminalDegree
  rw [dite_eq_left hu, actualBlockAtom_completion, ← ho, hD]
  simp

theorem completion_fiber (hc : c.Separable) (hx : c.Realized x P m) :
    (rawChartKey c x P m).2.2.1 ∈ completionFiber c
      (rawChartKey c x P m).1 (rawChartKey c x P m).2.1 := by
  intro b
  have h : (fun j => (rawChartKey c x P m).2.1 j + ∑ b, localDiscrepancy (compiledLayout c b)
      ((rawChartKey c x P m).1 b).1.1 j) = (chartCoordinates c.key x P m).e := by
    funext j
    simp only [rawChartKey, local_discrepancy hx]
    by_cases hj : c.chunkRetained j
    · obtain ⟨a, ha⟩ := id hj
      rw [mem_chunks] at ha
      rw [ite_eq_left hj, zero_add, Finset.sum_eq_single a, ite_eq_left ha]
      · intro a' _ hne
        exact ite_eq_right fun ha' => hne (chunk_owner hc ha' ha)
      · simp
    · rw [ite_eq_right hj, Finset.sum_eq_zero, add_zero]
      intro a _
      exact ite_eq_right fun ha => hj ⟨a, (mem_chunks a j).mpr ha⟩
  rw [h]
  rfl

theorem filter_index {α : Type} (f : α → Bool) (l : List α) : ∀ i, i < (l.filter f).length →
    ∃ n r, l[n]? = some r ∧ f r = true ∧ ((l.take n).filter f).length = i := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    by_cases ha : f a = true
    · cases i with
      | zero => exact ⟨0, a, rfl, ha, rfl⟩
      | succ i =>
        obtain ⟨n, r, h1, h2, h3⟩ := ih i (by simpa [ha] using hi)
        exact ⟨n+1, r, by simpa using h1, h2, by simp [ha, h3]⟩
    · obtain ⟨n, r, h1, h2, h3⟩ := ih i (by simpa [ha] using hi)
      exact ⟨n+1, r, by simpa using h1, h2, by simp [ha, h3]⟩

theorem sweep_keys (i : Fin c.key.schema.sweeps) :
    S12.CoordinateKey.sweepLeft i ∈ c.key.schema.first ∧
      S12.CoordinateKey.sweepRight i ∈ c.key.schema.first := by
  obtain ⟨n, r, h1, h2, h3⟩ := filter_index MosaicRequest.isSweep
    (mosaicRequests c.key.requests) i i.isLt
  have hm : (r,n) ∈ (mosaicRequests c.key.requests).zipIdx := List.mem_zipIdx_iff_getElem?.mpr h1
  have hr : requestCoordinates (mosaicRequests c.key.requests) n r =
      [.sweepLeft i, .sweepRight i] := by
    cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
    simp only [requestCoordinates, sweepRank, h3]
  constructor <;>
  · refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, rfl⟩)
    exact List.mem_flatMap.mpr ⟨(r,n), hm, by simp [hr]⟩

theorem first_value (q : S12.CoordinateKey) (hq : q ∈ c.key.schema.first)
    (hn : ∀ a j, q ≠ .freshMark a j) :
    firstValue c (chartCoordinates c.key x P m).Y q =
      mosaicFirstValue x P c.key.requests m q := by
  obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hq
  have h : ∃ i : Fin c.firsts, c.key.schema.first[i] = q := ⟨⟨k,hk⟩, hkq⟩
  unfold firstValue
  rw [dite_eq_left h]
  unfold chartCoordinates
  dsimp only
  rw [h.choose_spec]
  cases q <;> first | rfl | exact absurd rfl (hn _ _)

theorem nuisance_endpoint (hx : c.Realized x P m) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) :
    wordEndpoint ((rawChartKey c x P m).2.2.2 i) =
      (firstValue c (rawChartKey c x P m).2.2.1 (.sweepLeft i),
        firstValue c (rawChartKey c x P m).2.2.1 (.sweepRight i)) := by
  obtain ⟨p, hp⟩ := sweep_exists (x := x) (P := P) (m := m) c.key.requests i i.isLt
  obtain ⟨h1, h2⟩ := sweep_keys (c := c) i
  simp only [rawChartKey, ite_eq_right hi]
  rw [sweep_endpoint hx hp, first_value _ h1 (by simp), first_value _ h2 (by simp)]
  simp [mosaicFirstValue, hp]

theorem Gap4_of : P562.Gap4 := fun _ _ _ _ hc hx =>
  ⟨local_fiber hc hx, terminal_degree hc hx, completion_fiber hc hx, nuisance_endpoint hx⟩

#print axioms Gap4_of

end CriticalFK.P1117
