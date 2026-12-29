import CriticalFK.P1488Defs

/-! P1488: the incidence names. Every slot list of a record shows the codes of all names below a bound which is
read from the record; the names of the retained flags of a stage are below this bound. A raw record can be
recovered from the named one. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1488
open I01 S03 ST1 P506 P579

variable {n : ℕ+} {M : ST1.Decorated n}

instance : Encodable Name := Encodable.ofCountable _

def Name.size : Name → ℕ
  | .child _ k m => k + m
  | .ring _ k i _ => k + i
  | .chunk _ k _ => k

theorem small_finite (B : ℕ) : {a : Name | a.size < B}.Finite := by
  let f : (Fin 3 × Fin B × Fin B) ⊕ (Fin 3 × Fin B × Fin B × Bool) ⊕ (Bool × Fin B × Bool) → Name
    | .inl (j, k, m) => .child j k m
    | .inr (.inl (j, k, i, b)) => .ring j k i b
    | .inr (.inr (c, k, b)) => .chunk c k b
  refine (finite_range f).subset fun a ha => ?_
  rcases a with ⟨j, k, m⟩ | ⟨j, k, i, b⟩ | ⟨c, k, b⟩ <;> simp only [Name.size, mem_ofPred_eq] at ha
  · exact ⟨.inl (j, ⟨k, by omega⟩, ⟨m, by omega⟩), rfl⟩
  · exact ⟨.inr (.inl (j, ⟨k, by omega⟩, ⟨i, by omega⟩, b)), rfl⟩
  · exact ⟨.inr (.inr (c, ⟨k, ha⟩, b)), rfl⟩

/-- The codes of all names below `B`. -/
def names (B : ℕ) : List ℕ := (small_finite B).toFinset.toList.map Encodable.encode

theorem mem_names {B : ℕ} {a : Name} (h : a.size < B) : Encodable.encode a ∈ names B :=
  List.mem_map.2 ⟨a, by simpa using h, rfl⟩

/-- The largest numbers which one step can need. -/
def moveSize (m : S20.RetainedMove S20.DiskPayload) : ℕ := Nat.card (DiskDart m.filling.2) +
  match m.step with | .face side runs => (runWord side runs).length | .bridge _ _ => 0

def moves (R : PassageRecord) (j : Fin 3) : List (S20.RetainedMove S20.DiskPayload) :=
  if j = 0 then R.before.moves else if j = 1 then R.after.moves else (R.helper.map S20.RawBlock.moves).getD []

def chunkRuns (R : PassageRecord) (c : Bool) : List ℕ :=
  (R.seam.map fun q => if c then q.2.runs else q.1.runs).getD []

def listSize (l : List (S20.RetainedMove S20.DiskPayload)) : ℕ := l.length + (l.map moveSize).sum

def bound (R : PassageRecord) : ℕ := (listSize (moves R 0) + listSize (moves R 1) + listSize (moves R 2)) +
  ((chunkRuns R false).sum + (chunkRuns R false).length + ((chunkRuns R true).sum + (chunkRuns R true).length)) + 1

theorem list_bound {l : List (S20.RetainedMove S20.DiskPayload)} {k i : ℕ} {m} (h : l[k]? = some m) (hi : i < moveSize m) :
    k + i < listSize l := by
  obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.1 h
  have : moveSize m ≤ (l.map moveSize).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨m, he ▸ List.getElem_mem hk, rfl⟩)
  unfold listSize; omega

theorem move_bound (R : PassageRecord) (j : Fin 3) {k i : ℕ} {m} (h : (moves R j)[k]? = some m) (hi : i < moveSize m) :
    k + i < bound R := by
  have := list_bound h hi
  unfold bound
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> omega

/-- The names: every list shows all of them. -/
def allNames : IncidenceNames where
  slots R _ _ := names (bound R)
  pairings _ _ _ := []
  rotations _ _ _ := []
  rootSectors _ _ _ := []
  outer _ _ := []
  inner _ _ := []
  gluing _ _ := []
  corners _ _ := []
  direct _ := []

theorem listed {R : PassageRecord} {a : Name} (h0 : R.before.moves ≠ []) (h : a.size < bound R) :
    Listed (allNames.apply R) (Encodable.encode a) := by
  obtain ⟨m, l, hl⟩ := List.exists_cons_of_ne_nil h0
  refine .inl ⟨⟨m.step, m.filling, names (bound R), [], [], []⟩, ?_, mem_names h⟩
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [IncidenceNames.apply, IncidenceNames.block, allNames, hl]

/-! ### The raw record is recovered -/

def rawBlock (B : S20.RawBlock S20.DiskPayload) : S20.RawBlock S20.DiskPayload :=
  ⟨B.first, B.moves.map fun m => plainMove (m.step, m.filling)⟩
def rawChunk (g : S20.SeamChunk) : S20.SeamChunk := ⟨g.outerAnchor, g.innerAnchor, g.runs, [], [], [], []⟩
def raw (R : PassageRecord) : PassageRecord := { R with
  before := rawBlock R.before
  after := rawBlock R.after
  seam := R.seam.map fun g => (rawChunk g.1, rawChunk g.2)
  directIntervals := []
  helper := R.helper.map rawBlock }

theorem raw_block (N : IncidenceNames) (R : PassageRecord) (j : Fin 3) (B : S20.RawBlock S20.DiskPayload) :
    rawBlock (N.block R j B) = rawBlock B := by
  simp only [rawBlock, IncidenceNames.block, S20.RawBlock.mk.injEq, true_and]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  rfl

theorem raw_apply (N : IncidenceNames) (R : PassageRecord) : raw (N.apply R) = raw R := by
  have h : rawBlock ∘ N.block R 2 = rawBlock := funext fun B => raw_block N R 2 B
  simp only [raw, IncidenceNames.apply, raw_block, Option.map_map, h]
  rfl

theorem raw_plain (T : SegmentTrace) (lo k : ℕ) (f : ℤ) : rawBlock (T.block lo k f) = T.block lo k f := by
  simp only [rawBlock, SegmentTrace.block, List.map_map]; rfl

theorem raw_record (e : PassageCase) (r P : ℝ) (w : PassageView) : raw (passageRecord e r P w) = passageRecord e r P w := by
  simp only [raw, passageRecord, raw_plain, Option.map_map, Function.comp_def]
  split_ifs <;> rfl

theorem record_eq (N : IncidenceNames) {e : PassageCase} {r P : ℝ} {w w' : PassageView}
    (h : N.apply (passageRecord e r P w) = N.apply (passageRecord e r P w')) : passageRecord e r P w = passageRecord e r P w' := by
  have := congrArg raw h
  rwa [raw_apply, raw_apply, raw_record, raw_record] at this

/-! ### The names of a stage are below the bound of its record -/

section Bound
variable {W : Stage M} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

theorem Stage.Ok.trace_eq (h : W.Ok e r P) : W.trace = ⟨W.disk.filling.1, W.trace.steps, W.trace.survivor⟩ := by
  rw [← h.perimeter]
theorem Stage.Ok.run_eq (h : W.Ok e r P) : W.run = ⟨W.poly.filling.1, W.run.steps, W.run.survivor⟩ := by
  rw [← h.polyPerimeter]

theorem Stage.Ok.drawn (h : W.Ok e r P) (j : Fin 3) : Drawn (W.drawn j) := by
  have h1 : Drawn W.main := by
    rw [Stage.main, h.trace_eq]; exact P1487.drawn_of h.geo h.runs
  have h2 : Drawn W.inner := by
    rw [Stage.inner, h.run_eq]; exact P1487.drawn_of h.polyGeo h.polyRuns
  unfold Stage.drawn; split_ifs; exacts [h2, h1]

theorem Stage.Reads.moves (h : W.Reads e r P R) (j : Fin 3) :
    moves R j = (((W.drawn j).trace.steps.drop (W.first e r j)).take (count e r j)).map plainMove := by
  have h2 := h.helper
  fin_cases j
  · simp [P1488.moves, h.before, SegmentTrace.block, Stage.drawn, Stage.first, count, Stage.main, drawTrace]
  · simp [P1488.moves, h.after, SegmentTrace.block, Stage.drawn, Stage.first, count, Stage.main, drawTrace]
  · simp [P1488.moves, h2, SegmentTrace.block, Stage.drawn, Stage.first, count, Stage.inner, drawTrace]

theorem Stage.Reads.move (h : W.Reads e r P R) {j : Fin 3} {k : ℕ} (hk : k < count e r j) {x}
    (hx : (W.drawn j).trace.steps[W.first e r j + k]? = some x) : (P1488.moves R j)[k]? = some (plainMove x) := by
  rw [h.moves, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop, hx]; rfl

theorem Stage.Ok.inside (h : W.Ok e r P) {j : Fin 3} {k : ℕ} (hk : k < count e r j) :
    W.first e r j + k < (W.drawn j).trace.steps.length := by
  have h1 := h.cuts
  have h2 := h.long
  fin_cases j <;> simp [Stage.first, count, Stage.drawn, Stage.main, Stage.inner, drawTrace] at hk ⊢ <;> omega

theorem take_sum (l : List ℕ) (c m : ℕ) : basePos l (c + m) = basePos l c + (((l.drop c).take m).sum + ((l.drop c).take m).length) := by
  have : (l.take (c+m)).sum = (l.take c).sum + ((l.drop c).take m).sum := by
    rw [List.take_add, List.sum_append]
  simp only [basePos, this, List.length_take, List.length_drop]
  omega

theorem named_bound (hk : W.Ok e r P) (h : W.Reads e r P R) {a : Name} {u : Flag n} (ha : W.Named e r P a u) :
    a.size < bound R := by
  rcases a with ⟨j, k, m⟩ | ⟨j, k, i, b⟩ | ⟨c, k, b⟩
  · obtain ⟨h1, h2, -⟩ := ha
    obtain ⟨x, hx⟩ : ∃ x, (W.drawn j).trace.steps[W.first e r j + k]? = some x := ⟨_, List.getElem?_eq_getElem (hk.inside h1)⟩
    refine move_bound R j (h.move h1 hx) (h2.trans_le ?_)
    rw [((hk.drawn j).2.2.1 _ x hx).1]
    exact Nat.le_add_right _ _
  · obtain ⟨h1, side, runs, h2, -, -, hi, -⟩ := ha
    obtain ⟨x, hx, hs⟩ := Option.map_eq_some_iff.1 h2
    refine move_bound R j (h.move h1 hx) (hi.trans_le ?_)
    simp only [moveSize, plainMove, hs]
    exact Nat.le_add_left _ _
  · obtain ⟨h1, h2, -⟩ := ha
    have hs := h.seam h2
    rw [take_sum] at h1
    unfold Name.size bound chunkRuns
    rw [hs]
    cases c
    · simp only [Stage.corner, Bool.false_eq_true, ite_false] at h1
      simp only [seamChunk, Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true]
      omega
    · simp only [Stage.corner, ite_true] at h1
      simp only [seamChunk, Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true]
      omega

end Bound
end CriticalFK.P1488
