import CriticalFK.P1117Runs
import CriticalFK.I01DefsCompletion

/-! P1117: what one valid piece says about its raw word: a chunk has the
discrepancy of its runs, a sweep has the endpoint of its word. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1117
open I01

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- Runs of one chunk piece; `actualChunkRuns` reads this list. -/
def pieceRuns (p : MosaicPiece x) : List ℕ :=
  (List.range p.outerCount).map fun k => fibre p.panel (p.outerStart+k) - 1

theorem caller_of_state {a : S12.Address} {l : ℕ} {z}
    (h : mosaicState x a l = some z) : ∃ c, mosaicCaller x a = some c := by
  cases hc : mosaicCaller x a with
  | none => simp [mosaicState, hc] at h
  | some c => exact ⟨c, rfl⟩

theorem jump_spec {a : S12.Address} {ε : ℚ} {f : Bool} {rank j : ℕ} {e}
    (h : mosaicJump x a P ε f rank = some (j,e)) :
    (mosaicTrace x a)[j]? = some e ∧ j ∈ mosaicJumpIndices x a P ε f := by
  unfold mosaicJump at h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨he, List.mem_of_getElem? hi⟩

/-- Every read jump piece with a state before it is one step of the trace. -/
theorem jump_event {a : S12.Address} {ε : ℚ} {f : Bool} {rank j : ℕ} {e}
    (h : mosaicJump x a P ε f rank = some (j,e)) :
    ∃ z, mosaicState x a j = some z ∧ IsPeelEvent x.2.1 z e := by
  have he := (jump_spec h).1
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x a = some c := by
    cases hc : mosaicCaller x a with
    | none => simp [mosaicTrace, hc] at he
    | some c => exact ⟨c, rfl⟩
  exact P874.request_event hc he

theorem face_runs (p : MosaicPiece x) (z e) (hb : p.before = some z) (he : p.events = [e])
    (hz : IsPeelEvent x.2.1 z e)
    (hr : ∀ t u, p.request ≠ .central t u)
    (hc : ∃ s runs, e.step = .face s runs) :
    p.innerCount = (pieceRuns p).sum := by
  obtain ⟨s, runs, hs⟩ := hc
  have hp : p.panel = facePanel x.2.1 z e := by
    unfold MosaicPiece.panel
    split
    · exact absurd ‹_› (hr _ _)
    · simp [hb, he]
  have hi : p.innerCount = ((runs.drop p.outerStart).take p.outerCount).sum := by
    unfold MosaicPiece.innerCount
    split
    · exact absurd ‹_› (hr _ _)
    · simp [he, hs]
  rw [hi, ← slice_sum]
  unfold pieceRuns
  rw [hp]
  simp only [facePanel_eq hz hs]

theorem central_runs (p : MosaicPiece x) (t u) (hr : p.request = .central t u)
    (hle : p.outerStart ≤ p.outerStop) (hk : p.outerStop ≤ palmBlue x) :
    p.innerCount = (pieceRuns p).sum := by
  have hp : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [hr]
  have hi : p.innerCount = ((List.finRange (centralPanel x).length).filter fun i =>
        p.outerStart ≤ (centralPanel x).baseIndex i ∧
          (centralPanel x).baseIndex i < p.outerStart + p.outerCount).length - p.outerCount := by
    have : p.outerStart + p.outerCount = p.outerStop := by
      unfold MosaicPiece.outerCount; omega
    rw [this]
    unfold MosaicPiece.innerCount
    rw [hr]
  rw [hi, fibre_sum, pieceRuns, hp, sum_pred]
  rcases central_fibre x with h | h
  · left
    intro k hk'
    apply h
    unfold MosaicPiece.outerCount at hk'
    omega
  · exact Or.inr fun k => h _

/-- The main fact on chunks. -/
theorem chunk_runs {all : MosaicRequests} {i : ℕ} {r : MosaicRequest}
    (hr : r.isChunk = true) (hv : (readMosaicPiece x P all m i r).Valid P q m) :
    (readMosaicPiece x P all m i r).innerCount =
      (pieceRuns (readMosaicPiece x P all m i r)).sum := by
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hr
  | central t u =>
    obtain ⟨-, -, -, h⟩ := hv
    obtain ⟨-, -, -, -, -, -, h1, h2⟩ := h
    exact central_runs _ t u rfl h1.le h2
  | face a ε =>
    obtain ⟨-, hb, -, h⟩ := hv
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hb
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨z, hz, hp⟩ := jump_event hj
      have hs : ∃ s runs, e.step = .face s runs := by
        obtain ⟨he', hm⟩ := jump_spec hj
        have hm := (List.mem_filter.mp hm).2
        simp only [he', Option.map_some] at hm
        cases hs : e.step with
        | bridge s k => simp [hs] at hm
        | face s runs => exact ⟨s, runs, rfl⟩
      apply face_runs _ z e
      · simp [readMosaicPiece, MosaicRequest.address, hj, hz]
      · simp [readMosaicPiece, MosaicRequest.address, hj]
      · exact hp
      · simp [readMosaicPiece, MosaicRequest.address, hj]
      · exact hs
  | chunk a ε t u =>
    obtain ⟨-, hb, -, h⟩ := hv
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hb
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨z, hz, hp⟩ := jump_event hj
      have hs : ∃ s runs, e.step = .face s runs := by
        simp only [readMosaicPiece, MosaicRequest.address, hj] at h
        obtain ⟨-, -, -, -, -, -, -, -, -, e', he', s, runs, hs, -⟩ := h
        rw [List.mem_singleton.mp he'] at hs
        exact ⟨s, runs, hs⟩
      apply face_runs _ z e
      · simp [readMosaicPiece, MosaicRequest.address, hj, hz]
      · simp [readMosaicPiece, MosaicRequest.address, hj]
      · exact hp
      · simp [readMosaicPiece, MosaicRequest.address, hj]
      · exact hs

theorem step_change {b b' : S08.SideLengths} {a : F14.Step}
    (h : S08.lengthStep b a = some b') :
    ((b'.left : ℤ) - b.left, (b'.right : ℤ) - b.right) = wordEndpoint [S08.forgetStep a] := by
  cases a with
  | bridge s j =>
    simp only [S08.lengthStep] at h
    split_ifs at h with hj
    cases h
    cases s <;>
      simp [S08.SideLengths.get, S08.SideLengths.set, S08.forgetStep, F14.Step.side,
        F14.Step.increment, wordEndpoint] at hj ⊢ <;> omega
  | face s runs =>
    simp only [S08.lengthStep] at h
    split_ifs at h with hj
    cases h
    cases s <;>
      simp [S08.SideLengths.get, S08.SideLengths.set, S08.forgetStep, F14.Step.side,
        F14.Step.increment, wordEndpoint] at hj ⊢ <;> omega

theorem wordEndpoint_cons (a : S08.RawMove) (w : List S08.RawMove) :
    wordEndpoint (a :: w) = wordEndpoint [a] + wordEndpoint w := by
  simp [wordEndpoint]

/-- The lengths change along the trace by the raw moves. -/
theorem trace_change {a : S12.Address} {c} (hc : mosaicCaller x a = some c) : ∀ n l z w,
    mosaicState x a l = some z → mosaicState x a (l+n) = some w →
    (((mosaicTrace x a).drop l).take n).length = n →
    ((w.frame.lengths.left : ℤ) - z.frame.lengths.left,
      (w.frame.lengths.right : ℤ) - z.frame.lengths.right) =
      wordEndpoint ((((mosaicTrace x a).drop l).take n).map fun e => S08.forgetStep e.step) := by
  intro n
  induction n with
  | zero =>
    intro l z w hz hw _
    rw [Nat.add_zero, hz] at hw
    cases hw
    simp [wordEndpoint]
  | succ n ih =>
    intro l z w hz hw hl
    have hlt : l < (mosaicTrace x a).length := by
      rw [List.length_take, List.length_drop] at hl; omega
    have he : (mosaicTrace x a)[l]? = some (mosaicTrace x a)[l] := List.getElem?_eq_getElem hlt
    obtain ⟨y, hy, hp⟩ := P874.request_event hc he
    rw [hz] at hy
    cases hy
    have hs := P874.requestState_succ hc he
    rw [List.drop_eq_getElem_cons hlt] at hl ⊢
    rw [List.take_succ_cons] at hl ⊢
    have h1 := ih (l+1) _ w hs (by rw [← hw]; congr 1; omega) (by simpa using hl)
    rw [List.map_cons, wordEndpoint_cons, ← h1, ← step_change hp.2.2.2.1]
    simp

/-- The main fact on sweeps. -/
theorem sweep_change {all : MosaicRequests} {i : ℕ} {r : MosaicRequest}
    (hr : r.isSweep = true) (hv : (readMosaicPiece x P all m i r).Valid P q m) :
    wordEndpoint (((readMosaicPiece x P all m i r).events.map eventDecoration).map Prod.fst) =
      (readMosaicPiece x P all m i r).sideChange := by
  cases r with
  | fresh | central | bridge | terminal | face | chunk => simp [MosaicRequest.isSweep] at hr
  | sweep a t u =>
    obtain ⟨-, hb, ha, h⟩ := hv
    obtain ⟨-, -, hlt, hlen⟩ := h
    simp only [readMosaicPiece, MosaicRequest.address] at hb ha hlt hlen ⊢
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨c, hc⟩ := caller_of_state hz
    have := trace_change hc _ _ z w hz (by rw [Nat.add_sub_cancel' hlt.le]; exact hw) hlen
    simp only [MosaicPiece.sideChange, hz, hw, Option.map_some, Option.getD_some, List.map_map]
    exact this.symm

end CriticalFK.P1117
