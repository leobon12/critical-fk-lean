import CriticalFK.P564Marks
import CriticalFK.I01DefsCompletion
import CriticalFK.ST1MarkWitness

/-! For a fixed map the raw key reads finitely many callers with their traces, and then only the
marks: equal readings of two tapes give equal raw keys. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P564
open I01

/-- Gluing along a countable reader of the first variable. -/
theorem measurable_glue {U M C B : Type*} [MeasurableSpace U] [MeasurableSpace M]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [MeasurableSpace B]
    {f : U → M → B} {g : U → C} (hg : Measurable g) (hf : ∀ u, Measurable (f u))
    (h : ∀ u v, g u = g v → f u = f v) : Measurable fun z : U × M => f z.1 z.2 := by
  rcases isEmpty_or_nonempty U with _ | _
  · exact measurable_of_empty _
  let F : C → M → B := fun c => if hc : ∃ u, g u = c then f hc.choose
    else f (Classical.choice inferInstance)
  have hF : Measurable fun z : C × M => F z.1 z.2 := by
    apply measurable_from_prod_countable_right
    intro c
    by_cases hc : ∃ u, g u = c
    · simpa only [F, hc, dite_true] using hf _
    · simpa only [F, hc, dite_false] using hf _
  convert hF.comp ((hg.comp measurable_fst).prodMk measurable_snd) using 1
  funext z
  have hc : ∃ u, g u = g z.1 := ⟨z.1,rfl⟩
  simp only [Function.comp_apply, F, hc, dite_true]
  exact congrFun (h _ _ hc.choose_spec.symm) z.2

variable {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k))

/-- The continuous data of a sample with map M: area marks (never read here) and the tape. -/
abbrev Tape := ST1.MarkTriple (ST1.representative M).1.val × Seeds

abbrev sampleAt (u : Tape M) : FiniteSample k := (⟨M,u.1⟩,u.2)

/-- The same map with another tape. -/
abbrev tapeAt (u : Tape M) : PalmSample := ⟨k,(sampleAt M u,t)⟩

/-- What a piece reads from the caller at one address. -/
abbrev CallerData := Option (FanCaller (ST1.representative M)) × Option ℕ ×
  List (PeelEvent (ST1.representative M))

def callerData (a : S12.Address) (u : Tape M) : CallerData M :=
  (mosaicCaller (tapeAt M t u) a,
    (mosaicCaller (tapeAt M t u) a).bind (fun c => c.target (sampleAt M u)),
    mosaicTrace (tapeAt M t u) a)

/-- The sample with fixed marks. -/
abbrev corner : ST1.Sample (ST4.size k) := ⟨M,ST1.cornerMarks _⟩

theorem callerData_measurable (a : S12.Address) :
    Measurable fun u : Seeds => callerData M t a (ST1.cornerMarks _,u) := by
  have hc := mosaicCaller_measurable (corner M) t a
  refine hc.prodMk (Measurable.prodMk ?_ ?_)
  · exact measurable_varying (B := Option ℕ) (f := fun u (o : Option (Cl (corner M))) =>
      o.bind fun c => c.target (k := k) (corner M,u)) (fun o => by
        cases o with
        | none => exact measurable_const
        | some c => exact target_measurable (corner M) c) hc
  · exact measurable_varying (B := List (Ev (corner M))) (f := fun u (o : Option (Cl (corner M))) =>
      (o.map (callerTrace (k := k) (corner M,u))).getD []) (fun o => by
        cases o with
        | none => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Ev (corner M))))
        | some c => exact callerTrace_measurable (corner M) c) hc

variable {M t} {u v : Tape M}

theorem mosaicTrace_congr {a : S12.Address} (h : callerData M t a u = callerData M t a v) :
    mosaicTrace (tapeAt M t u) a = mosaicTrace (tapeAt M t v) a := congrArg (·.2.2) h

theorem mosaicState_congr {a : S12.Address} (h : callerData M t a u = callerData M t a v) (j : ℕ) :
    mosaicState (tapeAt M t u) a j = mosaicState (tapeAt M t v) a j := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  unfold mosaicTrace at h3
  unfold mosaicState
  cases hu : mosaicCaller (tapeAt M t u) a with
  | none => rw [hu] at h1; rw [← h1]; rfl
  | some c =>
    rw [hu] at h1 h2 h3
    rw [← h1] at h2 h3 ⊢
    simp only [Option.bind_some, Option.map_some, Option.getD_some] at h2 h3
    change (if j = 0 then _ else _) = (if j = 0 then _ else _)
    split
    · exact congrArg (fun q : Option ℕ => some (PeelState.mk c.disk
        (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf (q.getD c.active))))) h2
    · exact congrArg (fun q : List (PeelEvent (ST1.representative M)) =>
        (q[j-1]?).map (·.after)) h3

theorem mosaicJumpIndices_congr {a : S12.Address} (h : callerData M t a u = callerData M t a v)
    (P : ℝ) (ε : ℚ) (face : Bool) :
    mosaicJumpIndices (tapeAt M t u) a P ε face = mosaicJumpIndices (tapeAt M t v) a P ε face := by
  have := mosaicTrace_congr h
  unfold mosaicJumpIndices
  exact congrArg (fun q : List (PeelEvent (ST1.representative M)) =>
    (List.range q.length).filter fun i : ℕ =>
      match ((q[i]?).map (fun e => e.step) : Option F14.Step) with
      | some (.bridge _ j) => !face ∧ (ε:ℝ)*P < j
      | some (.face _ runs) => face ∧ (ε:ℝ)*P < max runs.length runs.sum
      | none => false) this

theorem mosaicJump_congr {a : S12.Address} (h : callerData M t a u = callerData M t a v)
    (P : ℝ) (ε : ℚ) (face : Bool) (r : ℕ) :
    mosaicJump (tapeAt M t u) a P ε face r = mosaicJump (tapeAt M t v) a P ε face r := by
  unfold mosaicJump
  rw [mosaicJumpIndices_congr h]
  exact congrArg (fun q : List (PeelEvent (ST1.representative M)) =>
    (mosaicJumpIndices (tapeAt M t v) a P ε face)[r]?.bind fun i => (q[i]?).bind fun e => some (i,e))
      (mosaicTrace_congr h)

theorem designatedStep_congr {a : S12.Address} (h : callerData M t a u = callerData M t a v)
    (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) :
    designatedStep (tapeAt M t u) P q m a i = designatedStep (tapeAt M t v) P q m a i := by
  simp only [designatedStep, mosaicJumpIndices_congr h]

theorem requestStep_congr {a : S12.Address} (h : callerData M t a u = callerData M t a v)
    (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (s : MosaicTime) :
    requestStep (tapeAt M t u) P q m a s = requestStep (tapeAt M t v) P q m a s := by
  cases s <;> simp only [requestStep, designatedStep_congr h]
  exact congrArg List.length (mosaicTrace_congr h)

/-- The same piece, read as a piece of the map with the other tape. -/
def conv (u v : Tape M) (p : MosaicPiece (tapeAt M t u)) : MosaicPiece (tapeAt M t v) :=
  ⟨p.request,p.first,p.last,p.before,p.after,p.events,p.outerStart,p.outerStop⟩

theorem readMosaicPiece_congr (P : ℝ) (qs : MosaicRequests) (m : MosaicMarks) (i : ℕ)
    (q : MosaicRequest) (h : callerData M t q.address u = callerData M t q.address v) :
    readMosaicPiece (tapeAt M t v) P qs m i q =
      conv u v (readMosaicPiece (tapeAt M t u) P qs m i q) := by
  have hs := mosaicState_congr h
  have ht := mosaicTrace_congr h
  have hr := requestStep_congr h P qs m
  have hj := mosaicJump_congr h P
  cases q with
  | fresh a => simp only [readMosaicPiece, conv, hs]
  | sweep a b c =>
    simp only [readMosaicPiece, conv, hs, hr]
    congr 1
    exact congrArg (fun q : List (PeelEvent (ST1.representative M)) =>
      (q.drop _).take _) ht.symm
  | terminal a b => simp only [readMosaicPiece, conv, hs, hr]
  | central b c => simp only [readMosaicPiece, conv, hs]; rfl
  | bridge a ε | face a ε | chunk a ε b c =>
    simp only [readMosaicPiece, conv, hs, hj]
    split <;> simp_all

theorem finiteMosaicPieces_congr (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (hd : ∀ q ∈ mosaicRequests h, callerData M t q.address u = callerData M t q.address v) :
    finiteMosaicPieces (tapeAt M t v) P h m =
      (finiteMosaicPieces (tapeAt M t u) P h m).map (conv u v) := by
  unfold finiteMosaicPieces
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨q,i⟩ hq
  exact readMosaicPiece_congr P _ m i q (hd q (List.fst_mem_of_mem_zipIdx hq))

/-! Readers of the list of pieces do not see the change of the tape. -/

theorem withSweep_conv (l : List (MosaicPiece (tapeAt M t u))) (j : ℕ) :
    pieceWithSweep (l.map (conv u v)) j = (pieceWithSweep l j).map (conv u v) := by
  unfold pieceWithSweep
  rw [List.filter_map, List.getElem?_map]
  rfl

theorem withChunk_conv (l : List (MosaicPiece (tapeAt M t u))) (j : ℕ) :
    pieceWithChunk (l.map (conv u v)) j = (pieceWithChunk l j).map (conv u v) := by
  unfold pieceWithChunk
  rw [List.filter_map, List.getElem?_map]
  rfl

theorem panel_conv (p : MosaicPiece (tapeAt M t u)) : (conv u v p).panel = p.panel := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | central _ _ => rfl
  | _ =>
    cases z with
    | none => rfl
    | some z =>
      cases l with
      | nil => rfl
      | cons e l =>
        obtain ⟨s,_,_,_⟩ := e
        cases s <;> rfl

theorem innerCount_conv (p : MosaicPiece (tapeAt M t u)) :
    (conv u v p).innerCount = p.innerCount := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q <;> rfl

theorem terminalDisk_conv (p : MosaicPiece (tapeAt M t u))
    (h : mosaicCaller (tapeAt M t u) p.request.address =
      mosaicCaller (tapeAt M t v) p.request.address) :
    (conv u v p).terminalDisk = p.terminalDisk := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  simp only [MosaicPiece.terminalDisk, MosaicPiece.terminalCell, conv] at h ⊢
  rw [h]
  rfl

theorem readMosaicPiece_request (x : PalmSample) (P : ℝ) (qs : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (q : MosaicRequest) : (readMosaicPiece x P qs m i q).request = q := by
  cases q <;> simp only [readMosaicPiece] <;> split <;> rfl

theorem request_mem {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {i : ℕ}
    {p : MosaicPiece x} (hp : (finiteMosaicPieces x P h m)[i]? = some p) :
    p.request ∈ mosaicRequests h := by
  obtain ⟨⟨q,k⟩,hq,rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hp)
  rw [readMosaicPiece_request]
  exact List.fst_mem_of_mem_zipIdx hq

/-- The raw reference data as a function of the sweep words and of the chunk readings. -/
def rawOf {n k : ℕ} (idx : Fin n → ℕ) (w : ℕ → List (S08.RawMove × StepDecoration))
    (len : Fin k → ℕ) (runs : Fin k → List ℕ) : ReferenceRaw n k :=
  (⟨fun i => (w (idx i)).length, fun i q => (w (idx i))[q]⟩, ⟨len, runs⟩)

theorem atom_eq (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    actualBlockAtom c b x P m =
      ((rawOf (fun i => (compiledLayout c b).sweeps[i]) (actualSweep x P c.key.requests m)
        (fun i => ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m)
          (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0)
        (fun i => actualChunkRuns x P c.key.requests m (compiledLayout c b).chunks[i].val),
        (compiledProgram c).eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e b),
      fun i => (((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[i]]?).bind
        (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩) := rfl

/-- The integers which are read from the labels of a birth and not from the pieces. -/
def birthValue (c : FiniteChartCode) (x : PalmSample) (i : Fin c.firsts) : ℤ :=
  match c.key.schema.first[i] with
  | .freshMark birth j => birthMarkValue x ((Encodable.decode birth).getD [],j)
  | _ => 0

/-- The integer of one mark as a function of the caller at its birth. -/
def markOf (u : Tape M) (j : ℕ) (o : Option (FanCaller (ST1.representative M))) : ℤ :=
  match o with
  | none => 0
  | some d => match j with
    | 0 => d.sourceIndex
    | j+1 => ((d.targetAt (sampleAt M u) j).map (fun s => d.originalRim.idxOf s)).getD 0

theorem birthMarkValue_eq (u : Tape M) (a : S12.Address) (j : ℕ) :
    birthMarkValue (tapeAt M t u) (a,j) = markOf u j (mosaicCaller (tapeAt M t u) a) := by
  cases h : mosaicCaller (tapeAt M t u) a with
  | none => simp only [birthMarkValue, h, markOf]
  | some d => cases j <;> simp only [birthMarkValue, h, markOf]

/-- The finite observation of the tape which fixes the raw key. -/
abbrev TapeData (c : FiniteChartCode) :=
  (Fin (mosaicRequests c.key.requests).length → CallerData M) × (Fin c.firsts → ℤ)

variable (M t) in
def tapeData (c : FiniteChartCode) (u : Tape M) : TapeData (M := M) c :=
  (fun i => callerData M t (mosaicRequests c.key.requests)[i].address u,
    birthValue c (tapeAt M t u))

section Congr
variable {c : FiniteChartCode} (h : tapeData M t c u = tapeData M t c v) (P : ℝ) (m : MosaicMarks)
include h

theorem data_of_tapeData : ∀ q ∈ mosaicRequests c.key.requests,
    callerData M t q.address u = callerData M t q.address v := by
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hq
  exact congrFun (congrArg Prod.fst h) ⟨i,hi⟩

theorem pieces_of_tapeData : finiteMosaicPieces (tapeAt M t v) P c.key.requests m =
    (finiteMosaicPieces (tapeAt M t u) P c.key.requests m).map (conv u v) :=
  finiteMosaicPieces_congr P _ m (data_of_tapeData h)

theorem actualSweep_congr (i : ℕ) : actualSweep (tapeAt M t v) P c.key.requests m i =
    actualSweep (tapeAt M t u) P c.key.requests m i := by
  unfold actualSweep
  rw [pieces_of_tapeData h, withSweep_conv]
  cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i <;> rfl

/-- Every reader of a chunk which does not see the tape. -/
theorem chunk_congr {B : Type} (F : ∀ w : Tape M, MosaicPiece (tapeAt M t w) → B)
    (hF : ∀ p, F v (conv u v p) = F u p) (d : B) (i : ℕ) :
    ((pieceWithChunk (finiteMosaicPieces (tapeAt M t v) P c.key.requests m) i).map (F v)).getD d =
    ((pieceWithChunk (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i).map (F u)).getD d := by
  rw [pieces_of_tapeData h, withChunk_conv]
  cases pieceWithChunk (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i with
  | none => rfl
  | some p => exact hF p

theorem outer_congr (i : ℕ) :
    ((pieceWithChunk (finiteMosaicPieces (tapeAt M t v) P c.key.requests m) i).map
      (·.outerCount)).getD 0 =
    ((pieceWithChunk (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i).map
      (·.outerCount)).getD 0 :=
  chunk_congr h P m (fun _ p => p.outerCount) (fun _ => rfl) 0 i

theorem chunkRuns_congr (i : ℕ) : actualChunkRuns (tapeAt M t v) P c.key.requests m i =
    actualChunkRuns (tapeAt M t u) P c.key.requests m i := by
  unfold actualChunkRuns
  rw [pieces_of_tapeData h, withChunk_conv]
  cases pieceWithChunk (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i with
  | none => rfl
  | some p =>
    exact congrArg (fun r : RingPanel (ST1.representative M) =>
      (List.range p.outerCount).map fun k => ((List.finRange r.length).filter
        (fun j => r.baseIndex j = p.outerStart+k)).length - 1) (panel_conv p)

theorem chartE_congr : (chartCoordinates c.key (tapeAt M t v) P m).e =
    (chartCoordinates c.key (tapeAt M t u) P m).e := by
  funext i
  exact congrArg₂ (fun a b : ℤ => a - b)
    (chunk_congr h P m (fun _ p => (p.innerCount : ℤ))
      (fun p => congrArg Nat.cast (innerCount_conv p)) 0 i.val)
    (chunk_congr h P m (fun _ p => (p.outerCount : ℤ)) (fun _ => rfl) 0 i.val)

theorem chartY_congr : (chartCoordinates c.key (tapeAt M t v) P m).Y =
    (chartCoordinates c.key (tapeAt M t u) P m).Y := by
  funext i
  have hb := congrFun (congrArg Prod.snd h) i
  simp only [tapeData, birthValue] at hb
  simp only [chartCoordinates]
  split
  · rename_i birth j hq
    rw [hq] at hb
    exact hb.symm
  · rename_i a hq
    cases ha : c.key.schema.first[i] with
    | freshMark birth j => exact absurd ha (hq birth j)
    | outer j =>
      simp only [mosaicFirstValue, pieces_of_tapeData h, withChunk_conv]
      cases pieceWithChunk (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) j <;> rfl
    | bridge j =>
      simp only [mosaicFirstValue, pieces_of_tapeData h, List.getElem?_map]
      cases (finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[j]? <;> rfl
    | sweepLeft j | sweepRight j =>
      simp only [mosaicFirstValue, pieces_of_tapeData h, withSweep_conv]
      cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) j <;> rfl

theorem terminal_congr (i : ℕ) :
    (((finiteMosaicPieces (tapeAt M t v) P c.key.requests m)[i]?).bind
      (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩ =
    (((finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[i]?).bind
      (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩ := by
  rw [pieces_of_tapeData h, List.getElem?_map]
  cases hp : (finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[i]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.bind_some]
    exact congrArg (Option.getD · ⟨0,S03.pointDisk⟩) (terminalDisk_conv p
      (congrArg Prod.fst (data_of_tapeData h _ (request_mem hp))))

theorem rawChartKey_congr : rawChartKey c (tapeAt M t v) P m = rawChartKey c (tapeAt M t u) P m := by
  have hatom : ∀ b, actualBlockAtom c b (tapeAt M t v) P m = actualBlockAtom c b (tapeAt M t u) P m := by
    intro b
    rw [atom_eq, atom_eq, show actualSweep (tapeAt M t v) P c.key.requests m =
      actualSweep (tapeAt M t u) P c.key.requests m from funext (actualSweep_congr h P m)]
    simp only [outer_congr h P m, chunkRuns_congr h P m,
      chartY_congr h P m, chartE_congr h P m, terminal_congr h P m]
  unfold rawChartKey
  simp only [hatom, actualSweep_congr h P m, chartY_congr h P m, chartE_congr h P m]

end Congr

end CriticalFK.P564
