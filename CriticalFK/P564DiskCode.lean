import CriticalFK.P564KeyBorel

/-! The kept tapes, the entry data and the entry tapes are Borel functions of the marked map. They
read the tape of the map inside of one disk, and this disk is one of countably many. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P564
open I01

/-- A map together with one embedded disk or none. -/
abbrev DiskCode := Σ k : ℕ, Σ M : ST1.F (ST4.size k), Option (EmbeddedDisk (ST1.representative M))

instance : MeasurableSpace DiskCode := ⊤
instance : DiscreteMeasurableSpace DiskCode := ⟨fun _ => trivial⟩
instance : Countable DiskCode := by infer_instance

abbrev DiskReader := (x : PalmSample) → MosaicMarks →
  Option (EmbeddedDisk (ST1.representative x.2.1.1.1))

def codeOf (f : DiskReader) (z : PalmSample × MosaicMarks) : DiskCode :=
  ⟨z.1.1,z.1.2.1.1.1,f z.1 z.2⟩

/-- A disk which is read from the pieces and the raw key is a Borel function. -/
theorem codeOf_measurable (c : FiniteChartCode) (P : ℝ) (f : DiskReader)
    (hm : ∀ x m m', finiteMosaicPieces x P c.key.requests m =
      finiteMosaicPieces x P c.key.requests m' → rawChartKey c x P m = rawChartKey c x P m' →
        f x m = f x m')
    (ht : ∀ {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (u v : Tape M),
      tapeData M t c u = tapeData M t c v → ∀ m, f (tapeAt M t v) m = f (tapeAt M t u) m) :
    Measurable (codeOf f) := by
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  refine measurable_glue (f := fun x m => codeOf f (x,m)) (sampleCode_measurable c)
    (fun x => ?_) ?_
  · apply marks_fibres _ ((finiteMosaicPieces_measurable x P c.key.requests).prodMk
      (rawChartKey_marks c x P))
    intro m m' he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    simp only [codeOf, hm x m m' h1 h2]
  · rintro ⟨k,⟨⟨M,a⟩,u⟩,t⟩ ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ h
    simp only [sampleCode, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact funext fun m => congrArg (fun o => (⟨k,M,o⟩ : DiskCode)) (ht M t (a,u) (a',u') h m).symm

section Congr
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M}

theorem terminalCell_conv (p : MosaicPiece (tapeAt M t u))
    (h : mosaicCaller (tapeAt M t u) p.request.address =
      mosaicCaller (tapeAt M t v) p.request.address) :
    (conv u v p).terminalCell = p.terminalCell := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  simp only [MosaicPiece.terminalCell, conv] at h ⊢
  rw [h]
  rfl

theorem withSweep_mem {x : PalmSample} {l : List (MosaicPiece x)} {i : ℕ} {p : MosaicPiece x}
    (h : pieceWithSweep l i = some p) : p ∈ l := by
  unfold pieceWithSweep at h
  exact List.mem_of_mem_filter (List.mem_of_getElem? h)

theorem blockDisk_congr {c : FiniteChartCode} (h : tapeData M t c u = tapeData M t c v)
    (b : Fin c.blocks) (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    actualBlockDisk c b (tapeAt M t v) P m i = actualBlockDisk c b (tapeAt M t u) P m i := by
  have ha : actualBlockAtom c b (tapeAt M t v) P m = actualBlockAtom c b (tapeAt M t u) P m :=
    congrFun (congrArg Prod.fst (rawChartKey_congr h P m)) b
  unfold actualBlockDisk
  rw [ha, pieces_of_tapeData h]
  split
  · rfl
  dsimp only
  split
  · cases (compiledLayout c b).sweeps[(blockDiskAt
      (actualBlockAtom c b (tapeAt M t u) P m) i).2.2.1]? with
    | none => rfl
    | some s =>
      simp only [Option.bind_eq_bind, Option.bind_some, withSweep_conv]
      cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) s <;> rfl
  · cases (compiledLayout c b).terminals[(blockDiskAt
      (actualBlockAtom c b (tapeAt M t u) P m) i).2.2.1]? with
    | none => rfl
    | some s =>
      simp only [Option.bind_eq_bind, Option.bind_some, List.getElem?_map]
      cases hp : (finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[s]? with
      | none => rfl
      | some p =>
        exact terminalCell_conv p (congrArg Prod.fst (data_of_tapeData h _ (request_mem hp)))

/-- The disk of an entry of one nuisance piece. -/
def pieceEntry (x : PalmSample) (p : MosaicPiece x) (j : ℕ) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) :=
  match p.request with
  | .terminal _ _ => if j = 0 then terminalEntry x p else none
  | .sweep _ _ _ => (((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort
      (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[j]?
  | _ => none

theorem sorted_disk {n : ℕ+} {N : ST1.Decorated n} (l : List (FanCaller N)) (j : ℕ) :
    ((l.mergeSort (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[j]?).map (·.disk) =
      ((l.map (·.disk)).mergeSort (fun a b => a.filling.1 ≥ b.filling.1))[j]? := by
  rw [← List.getElem?_map, List.map_mergeSort (s := fun a b => a.filling.1 ≥ b.filling.1)]
  intros
  rfl

theorem detached_disk {x : FiniteSample k} (c : FanCaller (ST1.representative x.1.1))
    (e : PeelEvent (ST1.representative x.1.1)) : (detachedCaller x c e).disk = e.child := by
  unfold detachedCaller
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem sweep_disks (x : PalmSample) (p : MosaicPiece x) :
    ((List.range p.events.length).filterMap (sweepEntry x p)).map (·.disk) =
      (List.range p.events.length).filterMap fun k =>
        (mosaicCaller x p.request.address).bind fun _ => (p.events[k]?).map (·.child) := by
  rw [List.map_filterMap]
  congr 1
  funext k
  unfold sweepEntry
  cases mosaicCaller x p.request.address with
  | none => rfl
  | some c =>
    cases p.events[k]? with
    | none => rfl
    | some e => exact congrArg some (detached_disk c e)

theorem pieceEntry_conv (p : MosaicPiece (tapeAt M t u)) (j : ℕ)
    (h : mosaicCaller (tapeAt M t u) p.request.address =
      mosaicCaller (tapeAt M t v) p.request.address) :
    (pieceEntry (tapeAt M t v) (conv u v p) j).map (·.disk) =
      (pieceEntry (tapeAt M t u) p j).map (·.disk) := by
  have ht := terminalCell_conv p h
  have hs1 := sweep_disks (tapeAt M t u) p
  have hs2 := sweep_disks (tapeAt M t v) (conv u v p)
  obtain ⟨q,a,b,z,w,l,i,i'⟩ := p
  cases q with
  | terminal a' t' =>
    simp only [pieceEntry, conv] at h ht ⊢
    split
    · simp only [terminalEntry]
      rw [← h, ht]
    · rfl
  | sweep a' t' u' =>
    simp only [pieceEntry, conv] at h hs1 hs2 ⊢
    rw [sorted_disk, sorted_disk]
    rw [← h] at hs2
    exact congrArg (fun l : List (EmbeddedDisk (ST1.representative M)) =>
      (l.mergeSort (fun a b => a.filling.1 ≥ b.filling.1))[j]?) (hs2.trans hs1.symm)
  | _ => rfl

theorem nuisanceEntry_eq (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    nuisanceEntry c x P m i = if ∃ g ∈ c.groups, i.unpair.1 ∈ g then none else
      ((finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?).bind
        fun p => pieceEntry x p i.unpair.2 := by
  unfold nuisanceEntry
  dsimp only
  split
  · rfl
  · rfl

theorem nuisanceDisk_congr {c : FiniteChartCode} (h : tapeData M t c u = tapeData M t c v)
    (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    (nuisanceEntry c (tapeAt M t v) P m i).map (·.disk) =
      (nuisanceEntry c (tapeAt M t u) P m i).map (·.disk) := by
  rw [nuisanceEntry_eq, nuisanceEntry_eq, pieces_of_tapeData h, List.getElem?_map]
  split
  · rfl
  cases hp : (finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[i.unpair.1]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.bind_some]
    exact pieceEntry_conv p _ (congrArg Prod.fst (data_of_tapeData h _ (request_mem hp)))

end Congr

theorem blockCode_measurable (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (i : ℕ) :
    Measurable (codeOf fun x m => actualBlockDisk c b x P m i) :=
  codeOf_measurable c P _ (fun x m m' h1 h2 => by
    have ha : actualBlockAtom c b x P m = actualBlockAtom c b x P m' :=
      congrFun (congrArg Prod.fst h2) b
    simp only [actualBlockDisk, ha, h1]) (fun _ _ _ _ h m => blockDisk_congr h b P m i)

theorem nuisanceCode_measurable (c : FiniteChartCode) (P : ℝ) (i : ℕ) :
    Measurable (codeOf fun x m => (nuisanceEntry c x P m i).map (·.disk)) :=
  codeOf_measurable c P _ (fun x m m' h1 _ => by simp only [nuisanceEntry_eq, h1])
    (fun _ _ _ _ h m => nuisanceDisk_congr h P m i)

end CriticalFK.P564
