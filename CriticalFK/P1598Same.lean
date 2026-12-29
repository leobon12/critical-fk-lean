import CriticalFK.P1302Rings
import CriticalFK.P1597Main
import CriticalFK.P1598Env

/-! P1598: what two charts with the same key and the same places share. Part 1: pieces and rings. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

abbrev rq (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests

/-- The piece number i. -/
abbrev pc (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : MosaicPiece x :=
  readMosaicPiece x P (rq c) m i r

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem pc_mem {i r} (h : (rq c)[i]? = some r) : pc c x P m i r ∈ finiteMosaicPieces x P c.key.requests m := by
  refine List.mem_of_getElem? (i := i) ?_
  rw [P865.pieces_get, P865.pieceAt, h]; rfl

theorem pc_get {i r} (h : (rq c)[i]? = some r) : (finiteMosaicPieces x P c.key.requests m)[i]? = some (pc c x P m i r) := by
  rw [P865.pieces_get, P865.pieceAt, h]; rfl

theorem pc_request (i r) : (pc c x P m i r).request = r := P562.readMosaicPiece_request ..

theorem mem_pc {p : MosaicPiece x} (hp : p ∈ finiteMosaicPieces x P c.key.requests m) :
    ∃ i r, (rq c)[i]? = some r ∧ p = pc c x P m i r ∧ p.request = r := by
  obtain ⟨i, h1, h2⟩ := piece_read hp
  exact ⟨i, _, h1, h2, rfl⟩

theorem chunk_index (c : FiniteChartCode) (j : Fin c.key.schema.chunks) : ∃ i r, (rq c)[i]? = some r ∧ r.isChunk = true ∧
    chunkRank (rq c) i = j ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j = some (pc c x P m i r) := by
  obtain ⟨n, r, h1, h2, h3⟩ := P1117.filter_index MosaicRequest.isChunk (rq c) j j.isLt
  refine ⟨n, r, h1, h2, h3, fun x P m => ?_⟩
  have h := P865.outer_value (x := x) (P := P) (m := m) h1 h2
  rwa [show chunkRank (rq c) n = j from h3] at h

theorem sweep_index (c : FiniteChartCode) (j : Fin c.key.schema.sweeps) : ∃ i r, (rq c)[i]? = some r ∧ r.isSweep = true ∧
    sweepRank (rq c) i = j ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j = some (pc c x P m i r) := by
  obtain ⟨n, r, h1, h2, h3⟩ := P1117.filter_index MosaicRequest.isSweep (rq c) j j.isLt
  refine ⟨n, r, h1, h2, h3, fun x P m => ?_⟩
  have h := P865.sweep_value (x := x) (P := P) (m := m) h1 h2
  rwa [show sweepRank (rq c) n = j from h3] at h

/-- Request of the slice number j. -/
def cI (c : FiniteChartCode) (j : Fin c.key.schema.chunks) : ℕ := (chunk_index c j).choose
def cR (c : FiniteChartCode) (j : Fin c.key.schema.chunks) : MosaicRequest := (chunk_index c j).choose_spec.choose
theorem c_spec (j : Fin c.key.schema.chunks) : (rq c)[cI c j]? = some (cR c j) ∧ (cR c j).isChunk = true ∧
    chunkRank (rq c) (cI c j) = j ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j = some (pc c x P m (cI c j) (cR c j)) :=
  (chunk_index c j).choose_spec.choose_spec

/-- Request of the sweep number j. -/
def sI (c : FiniteChartCode) (j : Fin c.key.schema.sweeps) : ℕ := (sweep_index c j).choose
def sR (c : FiniteChartCode) (j : Fin c.key.schema.sweeps) : MosaicRequest := (sweep_index c j).choose_spec.choose
theorem s_spec (j : Fin c.key.schema.sweeps) : (rq c)[sI c j]? = some (sR c j) ∧ (sR c j).isSweep = true ∧
    sweepRank (rq c) (sI c j) = j ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j = some (pc c x P m (sI c j) (sR c j)) :=
  (sweep_index c j).choose_spec.choose_spec

/-- The slice number j, the sweep number j. -/
def sl (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (j : Fin c.key.schema.chunks) : MosaicPiece x :=
  pc c x P m (cI c j) (cR c j)
def sw (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (j : Fin c.key.schema.sweeps) : MosaicPiece x :=
  pc c x P m (sI c j) (sR c j)

theorem sl_get (j : Fin c.key.schema.chunks) : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j = some (sl c x P m j) := (c_spec j).2.2.2 x P m
theorem sw_get (j : Fin c.key.schema.sweeps) : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j = some (sw c x P m j) := (s_spec j).2.2.2 x P m
theorem sl_mem (j) : sl c x P m j ∈ finiteMosaicPieces x P c.key.requests m := pc_mem (c_spec j).1
theorem sw_mem (j) : sw c x P m j ∈ finiteMosaicPieces x P c.key.requests m := pc_mem (s_spec j).1
theorem sl_request (j) : (sl c x P m j).request = cR c j := pc_request ..
theorem sw_request (j) : (sw c x P m j).request = sR c j := pc_request ..

/-- The ring word of a slice. -/
def ringRuns (p : MosaicPiece x) : List ℕ := match p.request with
  | .central _ _ => centralRuns x
  | _ => match ((p.events.head?).map (·.step) : Option F14.Step) with
    | some (.face _ runs) => runs
    | _ => []

theorem ring_central {p : MosaicPiece x} (h : ∃ t u, p.request = .central t u) : ringRuns p = centralRuns x := by
  obtain ⟨t, u, h⟩ := h; simp [ringRuns, h]

theorem ring_jump {p : MosaicPiece x} (h : p.request.isJump = true) {e} (he : p.events = [e]) :
    ringRuns p = match e.step with | .face _ runs => runs | _ => [] := by
  unfold ringRuns
  cases hr : p.request <;> rw [hr] at h <;> simp [MosaicRequest.isJump] at h <;> simp [he] <;>
    cases e.step <;> rfl

theorem chunk_cases {r : MosaicRequest} (h : r.isChunk = true) : (∃ t u, r = .central t u) ∨ r.isJump = true := by
  cases r <;> simp_all [MosaicRequest.isChunk, MosaicRequest.isJump]

/-- A designated ring. -/
theorem chunk_face (hx : finiteMosaicAdmissible x P c.key.requests m) {i r} (hi : (rq c)[i]? = some r)
    (hc : r.isChunk = true) (hj : r.isJump = true) : ∃ e s runs, (pc c x P m i r).events = [e] ∧ e.step = .face s runs ∧
      (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e ∧ ringRuns (pc c x P m i r) = runs ∧
      ((∃ a ε, r = .face a ε) → (pc c x P m i r).outerStart = 0 ∧ (pc c x P m i r).outerStop = runs.length) := by
  have hp := pc_mem (x := x) (P := P) (m := m) hi
  obtain ⟨e, he, -, ht, -⟩ := jump_facts hx hp (by rw [pc_request]; exact hj)
  rw [pc_request] at ht
  have hv := (hx.2.1 _ hp).2.1
  have key : ∀ ε, mosaicJump x r.address P ε true (m.2[i]?.getD 0) = some ((pc c x P m i r).first, e) →
      ∃ s runs, e.step = .face s runs := by
    intro ε h
    have h1 := (P1117.jump_spec h).2
    unfold mosaicJumpIndices at h1
    have h2 := (List.mem_filter.1 h1).2
    rw [ht] at h2
    simp only [Option.map_some] at h2
    cases hs : e.step with
    | bridge => rw [hs] at h2; simp at h2
    | face s runs => exact ⟨s, runs, rfl⟩
  have hr : ringRuns (pc c x P m i r) = match e.step with | .face _ runs => runs | _ => [] :=
    ring_jump (by rw [pc_request]; exact hj) he
  cases r with
  | fresh | sweep | central | terminal | bridge => simp [MosaicRequest.isChunk, MosaicRequest.isJump] at hc hj
  | face a ε =>
    rcases h : mosaicJump x a P ε true (m.2[i]?.getD 0) with _ | ⟨n, e'⟩
    · simp [pc, readMosaicPiece, MosaicRequest.address, h] at hv
    · have h1 : (pc c x P m i (.face a ε)).first = n := by simp [pc, readMosaicPiece, MosaicRequest.address, h]
      have h2 : (pc c x P m i (.face a ε)).events = [e'] := by simp [pc, readMosaicPiece, MosaicRequest.address, h]
      rw [he, List.singleton_inj] at h2
      subst h2
      obtain ⟨s, runs, hs⟩ := key ε (by rw [h1]; exact h)
      refine ⟨e, s, runs, he, hs, ht, by rw [hr, hs], fun _ => ?_⟩
      simp [pc, readMosaicPiece, MosaicRequest.address, h, hs]
  | chunk a ε t u =>
    rcases h : mosaicJump x a P ε true (m.2[i]?.getD 0) with _ | ⟨n, e'⟩
    · simp [pc, readMosaicPiece, MosaicRequest.address, h] at hv
    · have h1 : (pc c x P m i (.chunk a ε t u)).first = n := by simp [pc, readMosaicPiece, MosaicRequest.address, h]
      have h2 : (pc c x P m i (.chunk a ε t u)).events = [e'] := by simp [pc, readMosaicPiece, MosaicRequest.address, h]
      rw [he, List.singleton_inj] at h2
      subst h2
      obtain ⟨s, runs, hs⟩ := key ε (by rw [h1]; exact h)
      exact ⟨e, s, runs, he, hs, ht, by rw [hr, hs], fun h => by obtain ⟨_, _, h⟩ := h; cases h⟩

theorem central_length (x : PalmSample) : (centralRuns x).length = palmBlue x := by simp [centralRuns]

theorem cut_eq {r : List ℕ} {a n : ℕ} (h : a + n ≤ r.length) :
    (List.range n).map (fun k => r.getD (a+k) 0) = cut r a (a+n) := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range, cut_length h]; omega) fun k h1 h2 => ?_
  rw [List.length_map, List.length_range] at h1
  have h3 := cut_getD (r := r) (a := a) (b := a+n) (n := a+k) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at h3
  rw [List.getElem_map, List.getElem_range, ← h3]
  simp [List.getD_eq_getElem?_getD, h2]

theorem jump_before {i r} (h : r.isJump = true) (he : (pc c x P m i r).events ≠ []) :
    (pc c x P m i r).before = mosaicState x r.address (pc c x P m i r).first := by
  cases r <;> simp [MosaicRequest.isJump] at h <;> simp only [pc, readMosaicPiece, MosaicRequest.address] at he ⊢ <;>
    split at he <;> simp_all

/-- **A slice reads its part of the ring word.** -/
theorem slice_runs (hx : finiteMosaicAdmissible x P c.key.requests m) (j : Fin c.key.schema.chunks) :
    actualChunkRuns x P c.key.requests m j = cut (ringRuns (sl c x P m j)) (sl c x P m j).outerStart (sl c x P m j).outerStop ∧
      (sl c x P m j).outerStart ≤ (sl c x P m j).outerStop ∧ (sl c x P m j).outerStop ≤ (ringRuns (sl c x P m j)).length := by
  have hle := chunk_le hx (sl_mem j) (by rw [sl_request]; exact (c_spec j).2.1)
  have hrun : actualChunkRuns x P c.key.requests m j = P1117.pieceRuns (sl c x P m j) := by
    unfold actualChunkRuns; rw [sl_get]; rfl
  have hstop : (sl c x P m j).outerStop ≤ (ringRuns (sl c x P m j)).length ∧
      ∀ n < (ringRuns (sl c x P m j)).length, P1117.fibre (sl c x P m j).panel n - 1 = (ringRuns (sl c x P m j)).getD n 0 := by
    rcases chunk_cases (c_spec j).2.1 with ⟨t, u, hr⟩ | hj
    · have hr' : (sl c x P m j).request = .central t u := by rw [sl_request, hr]
      rw [ring_central ⟨t, u, hr'⟩, central_length]
      refine ⟨?_, fun n hn => ?_⟩
      · have hv := (hx.2.1 _ (sl_mem j)).2.2.2
        rw [hr'] at hv
        exact hv.2.2.2.2.2.2.2
      · have hp : (sl c x P m j).panel = centralPanel x := by unfold MosaicPiece.panel; rw [hr']
        rw [hp]
        simp [centralRuns, List.getD_eq_getElem?_getD, hn, P1117.fibre]
    · obtain ⟨e, s, runs, h1, h2, h3, h4, -⟩ := chunk_face hx (c_spec j).1 (c_spec j).2.1 hj
      have hj' : (sl c x P m j).request.isJump = true := by rw [sl_request]; exact hj
      obtain ⟨e', h5, -, -, h6, -, -⟩ := jump_facts hx (sl_mem j) hj'
      have h1' : (sl c x P m j).events = [e] := h1
      rw [h1', List.singleton_inj] at h5
      subst h5
      have h4' : ringRuns (sl c x P m j) = runs := h4
      rw [h4']
      refine ⟨by rw [h2] at h6; exact h6, fun n _ => ?_⟩
      have hb := (hx.2.1 _ (sl_mem j)).2.1
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hb
      have hp : (sl c x P m j).panel = facePanel x.2.1 z e := by
        unfold MosaicPiece.panel
        split
        · rename_i h7; rw [h7] at hj'; simp [MosaicRequest.isJump] at hj'
        · simp [hz, h1']
      rw [hp]
      have hev : IsPeelEvent x.2.1 z e := by
        obtain ⟨d, hd⟩ := P1118.caller_of_trace h3
        obtain ⟨z', hz', hv, -⟩ := P872.step_data hd h3
        have hz'' : mosaicState x (cR c j).address (sl c x P m j).first = some z := by
          rw [← hz]
          exact (jump_before hj (by change (sl c x P m j).events ≠ []; rw [h1']; simp)).symm
        have : mosaicState x (cR c j).address (sl c x P m j).first = some z' := hz'
        rw [hz''] at this
        cases this
        exact hv
      exact P1117.facePanel_eq hev h2 n
  refine ⟨?_, hle, hstop.1⟩
  rw [hrun]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  unfold P1117.pieceRuns MosaicPiece.outerCount
  rw [hd, Nat.add_sub_cancel_left, ← cut_eq (by omega)]
  refine List.map_congr_left fun k hk => ?_
  have := List.mem_range.1 hk
  exact hstop.2 _ (by omega)

end CriticalFK.P1598
