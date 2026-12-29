import CriticalFK.P564Tapes
import CriticalFK.P551Finite

/-! P963: every entry of a chart is found in two steps. First a countable task is read from the
pieces: the caller of one piece, its terminal disk and its events. Then the tape is read once more,
for the source and the direction of the new caller. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P963
open I01 P564

variable {k : ℕ} (M : ST1.F (ST4.size k))

/-- Caller, terminal disk, last step, events and request of one piece. -/
abbrev PieceData := Option (FanCaller (ST1.representative M)) ×
  Option (EmbeddedDisk (ST1.representative M)) × ℕ ×
  List (PeelEvent (ST1.representative M)) × MosaicRequest

/-- Data of a piece, kind of the entry (0 terminal, 1 sweep, 2 nuisance) and its rank. -/
abbrev Task := Option (PieceData M × ℕ × ℕ)

abbrev TaskCode := Σ k : ℕ, Σ M : ST1.F (ST4.size k), Task M

instance : MeasurableSpace TaskCode := ⊤
instance : DiscreteMeasurableSpace TaskCode := ⟨fun _ => trivial⟩
instance : Countable TaskCode := by infer_instance

def pieceData (x : PalmSample) (p : MosaicPiece x) : PieceData x.2.1.1.1 :=
  (mosaicCaller x p.request.address,p.terminalCell,p.last,p.events,p.request)

def blockTask (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (i : ℕ) (x : PalmSample)
    (m : MosaicMarks) : Task x.2.1.1.1 :=
  if (blockDisks (actualBlockAtom c b x P m)).length ≤ i then none else
    let d := blockDiskAt (actualBlockAtom c b x P m) i
    if d.2.1 then ((compiledLayout c b).sweeps[d.2.2.1]?).bind fun s =>
      (pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s).map
        fun p => (pieceData x p,1,d.2.2.2)
    else ((compiledLayout c b).terminals[d.2.2.1]?).bind fun t =>
      ((finiteMosaicPieces x P c.key.requests m)[t]?).map fun p => (pieceData x p,0,0)

def nuisanceTask (c : FiniteChartCode) (P : ℝ) (i : ℕ) (x : PalmSample)
    (m : MosaicMarks) : Task x.2.1.1.1 :=
  if ∃ g ∈ c.groups, i.unpair.1 ∈ g then none else
    ((finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?).map
      fun p => (pieceData x p,2,i.unpair.2)

def cutTask (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ) (x : PalmSample)
    (m : MosaicMarks) : Task x.2.1.1.1 :=
  match b with
  | some b => blockTask c b P i x m
  | none => nuisanceTask c P i x m

variable {M} {t : ST1.Flag (ST4.size k)} {u v : Tape M}

theorem pieceData_conv (p : MosaicPiece (tapeAt M t u))
    (h : mosaicCaller (tapeAt M t u) p.request.address =
      mosaicCaller (tapeAt M t v) p.request.address) :
    pieceData (tapeAt M t v) (conv u v p) = pieceData (tapeAt M t u) p :=
  Prod.ext h.symm (Prod.ext (terminalCell_conv p h) rfl)

theorem cutTask_congr {c : FiniteChartCode} (h : tapeData M t c u = tapeData M t c v)
    (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ) (m : MosaicMarks) :
    cutTask c P b i (tapeAt M t v) m = cutTask c P b i (tapeAt M t u) m := by
  have hd : ∀ p ∈ finiteMosaicPieces (tapeAt M t u) P c.key.requests m,
      pieceData (tapeAt M t v) (conv u v p) = pieceData (tapeAt M t u) p := by
    intro p hp
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hp
    exact pieceData_conv p (congrArg Prod.fst (data_of_tapeData h _ (request_mem hj)))
  have hg : ∀ (j a r : ℕ),
      ((finiteMosaicPieces (tapeAt M t v) P c.key.requests m)[j]?).map
        (fun p => ((pieceData (tapeAt M t v) p,a,r) : PieceData M × ℕ × ℕ)) =
      ((finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[j]?).map
        (fun p => (pieceData (tapeAt M t u) p,a,r)) := by
    intro j a r
    rw [pieces_of_tapeData h, List.getElem?_map]
    cases hp : (finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[j]? with
    | none => rfl
    | some p => exact congrArg (fun d => some (d,a,r)) (hd p (List.mem_of_getElem? hp))
  have hs : ∀ (j a r : ℕ),
      (pieceWithSweep (finiteMosaicPieces (tapeAt M t v) P c.key.requests m) j).map
        (fun p => ((pieceData (tapeAt M t v) p,a,r) : PieceData M × ℕ × ℕ)) =
      (pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) j).map
        (fun p => (pieceData (tapeAt M t u) p,a,r)) := by
    intro j a r
    rw [pieces_of_tapeData h, withSweep_conv]
    cases hp : pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) j with
    | none => rfl
    | some p => exact congrArg (fun d => some (d,a,r)) (hd p (withSweep_mem hp))
  cases b with
  | none =>
    unfold cutTask nuisanceTask
    dsimp only
    split
    · rfl
    · exact hg _ _ _
  | some b =>
    have ha : actualBlockAtom c b (tapeAt M t v) P m = actualBlockAtom c b (tapeAt M t u) P m :=
      congrFun (congrArg Prod.fst (rawChartKey_congr h P m)) b
    unfold cutTask blockTask
    dsimp only
    rw [ha]
    split
    · rfl
    split
    · exact congrArg (Option.bind _) (funext fun s => hs s _ _)
    · exact congrArg (Option.bind _) (funext fun s => hg s _ _)

def taskCode (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ)
    (z : PalmSample × MosaicMarks) : TaskCode := ⟨z.1.1,z.1.2.1.1.1,cutTask c P b i z.1 z.2⟩

/-- The task is a Borel function of the marked map and the marks (as in `P564.codeOf_measurable`). -/
theorem taskCode_measurable (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ) :
    Measurable (taskCode c P b i) := by
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  refine measurable_glue (f := fun x m => taskCode c P b i (x,m)) (sampleCode_measurable c)
    (fun x => ?_) ?_
  · apply marks_fibres _ ((finiteMosaicPieces_measurable x P c.key.requests).prodMk
      (rawChartKey_marks c x P))
    intro m m' he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    have ha : ∀ b, actualBlockAtom c b x P m = actualBlockAtom c b x P m' :=
      congrFun (congrArg Prod.fst h2)
    cases b <;> simp only [taskCode, cutTask, blockTask, nuisanceTask, ha, h1]
  · rintro ⟨k,⟨⟨M,a⟩,u⟩,t⟩ ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ h
    simp only [sampleCode, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact funext fun m => congrArg (fun o => (⟨k,M,o⟩ : TaskCode))
      (cutTask_congr (u := (a,u)) (v := (a',u')) h P b i m).symm

end CriticalFK.P963
