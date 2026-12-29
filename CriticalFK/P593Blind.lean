import CriticalFK.P593Limit
import CriticalFK.P564DiskCode
import CriticalFK.P1115
import CriticalFK.K20Tapes

/-! P593: `Blind`. The chart event, the axes and the payloads of a finite map read neither its three area marks nor the seeds
which no request uses. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 P594 P564

/-! The seeds. -/

section seeds
variable {c : FiniteChartCode} {m m' : MosaicMarks}

/-- The two marks agree at all cuts of the chart. -/
structure Alike (c : FiniteChartCode) (m m' : MosaicMarks) : Prop where
  ranks : m.2 = m'.2
  times : ∀ q ∈ mosaicRequests c.key.requests, ∀ t ∈ q.times, mosaicTime m t = mosaicTime m' t

theorem Alike.symm (h : Alike c m m') : Alike c m' m := ⟨h.ranks.symm, fun q hq t ht => (h.times q hq t ht).symm⟩

theorem alike_used (c : FiniteChartCode) (m : MosaicMarks) : Alike c m (usedMarks c m) := by
  refine ⟨rfl, fun q hq t ht => ?_⟩
  cases t with
  | mark lo hi k =>
    have hk : ((4,[],k) : SeedKey) ∈ usedKeys c :=
      List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, List.mem_flatMap.2 ⟨q, hq, ht⟩, rfl⟩)
    simp only [mosaicTime, usedMarks, hk, ite_true]
  | _ => rfl

variable (h : Alike c m m') (x : PalmSample) (P : ℝ)
include h

theorem designated_alike (q : MosaicRequests) (a : S12.Address) (i : ℕ) : designatedStep x P q m a i = designatedStep x P q m' a i := by
  unfold designatedStep; rw [h.ranks]

theorem step_alike (qs : MosaicRequests) (a : S12.Address) {t : MosaicTime} (ht : mosaicTime m t = mosaicTime m' t) :
    requestStep x P qs m a t = requestStep x P qs m' a t := by
  cases t <;> simp only [requestStep, designated_alike h, ht]

theorem read_alike (qs : MosaicRequests) (i : ℕ) {q : MosaicRequest} (hq : q ∈ mosaicRequests c.key.requests) :
    readMosaicPiece x P qs m i q = readMosaicPiece x P qs m' i q := by
  have ht := h.times q hq
  cases q with
  | sweep a t u =>
    have h1 := step_alike h x P qs a (ht t (by simp [MosaicRequest.times]))
    have h2 := step_alike h x P qs a (ht u (by simp [MosaicRequest.times]))
    simp only [readMosaicPiece, MosaicRequest.address, h1, h2]
  | terminal a t =>
    have h1 := step_alike h x P qs a (ht t (by simp [MosaicRequest.times]))
    simp only [readMosaicPiece, MosaicRequest.address, h1]
  | chunk a ε t u =>
    have h1 := ht t (by simp [MosaicRequest.times])
    have h2 := ht u (by simp [MosaicRequest.times])
    simp only [readMosaicPiece, h.ranks, h1, h2]
  | central t u =>
    have h1 := ht t (by simp [MosaicRequest.times])
    have h2 := ht u (by simp [MosaicRequest.times])
    simp only [readMosaicPiece, h1, h2]
  | _ => simp only [readMosaicPiece, h.ranks]

theorem pieces_alike : finiteMosaicPieces x P c.key.requests m = finiteMosaicPieces x P c.key.requests m' :=
  List.map_congr_left fun ⟨_, i⟩ hq => read_alike h x P _ i (List.fst_mem_of_mem_zipIdx hq)

omit h in
theorem interior_alike {t : MosaicTime} (ht : mosaicTime m t = mosaicTime m' t) : t.Interior m ↔ t.Interior m' := by
  cases t <;> simp only [MosaicTime.Interior, ht]

theorem validTime_alike (qs : MosaicRequests) (a : S12.Address) {t : MosaicTime} (ht : mosaicTime m t = mosaicTime m' t) :
    ValidTime x P qs m a t ↔ ValidTime x P qs m' a t := by
  simp only [ValidTime, interior_alike ht, designated_alike h]

theorem valid_alike (qs : MosaicRequests) (p : MosaicPiece x) (hp : p.request ∈ mosaicRequests c.key.requests) :
    p.Valid P qs m ↔ p.Valid P qs m' := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  have ht := h.times q hp
  cases q with
  | sweep a t u =>
    simp only [MosaicPiece.Valid, validTime_alike h x P qs a (ht t (by simp [MosaicRequest.times])),
      validTime_alike h x P qs a (ht u (by simp [MosaicRequest.times]))]
  | terminal a t =>
    simp only [MosaicPiece.Valid, validTime_alike h x P qs a (ht t (by simp [MosaicRequest.times]))]
  | chunk a ε t u =>
    have h1 := ht t (by simp [MosaicRequest.times])
    have h2 := ht u (by simp [MosaicRequest.times])
    simp only [MosaicPiece.Valid, interior_alike h1, interior_alike h2, h1, h2]
  | central t u =>
    have h1 := ht t (by simp [MosaicRequest.times])
    have h2 := ht u (by simp [MosaicRequest.times])
    simp only [MosaicPiece.Valid, interior_alike h1, interior_alike h2, h1, h2]
  | _ => exact Iff.rfl

theorem instruction_alike (i : ℕ) (p : MosaicPiece x) (hp : p.request ∈ mosaicRequests c.key.requests) :
    p.instruction P m i = p.instruction P m' i := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  have ht := h.times q hp
  cases q with
  | chunk a ε t u =>
    simp only [MosaicPiece.instruction, ht t (by simp [MosaicRequest.times]), ht u (by simp [MosaicRequest.times])]
  | central t u =>
    simp only [MosaicPiece.instruction, ht t (by simp [MosaicRequest.times]), ht u (by simp [MosaicRequest.times])]
  | _ => rfl

theorem mosaic_alike : finiteMosaic x P c.key.requests m = finiteMosaic x P c.key.requests m' := by
  have e : (finiteMosaicPieces x P c.key.requests m').zipIdx.map (fun (p,i) => p.instruction P m i) =
      (finiteMosaicPieces x P c.key.requests m').zipIdx.map (fun (p,i) => p.instruction P m' i) :=
    List.map_congr_left fun ⟨p, i⟩ hp => instruction_alike h x P i p (P1115.piece_request (List.fst_mem_of_mem_zipIdx hp))
  unfold finiteMosaic
  simp only [pieces_alike h x P, e]

theorem shape_alike (hs : marksHaveShape (mosaicRequests c.key.requests) m) : marksHaveShape (mosaicRequests c.key.requests) m' := by
  unfold marksHaveShape MarksSeparate at hs ⊢
  rwa [← h.ranks]

theorem realized_alike (hr : c.Realized x P m) : c.Realized x P m' := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩, hc⟩ := hr
  have hp := pieces_alike h x P
  refine ⟨⟨shape_alike h h1, fun p hpm => ?_, hp ▸ h3, hp ▸ h4, mosaic_alike h x P ▸ h5, mosaic_alike h x P ▸ h6,
    mosaic_alike h x P ▸ h7, h8, ?_, h10⟩, ?_⟩
  · rw [← hp] at hpm
    exact (valid_alike h x P _ p (P1115.piece_request hpm)).1 (h2 p hpm)
  · unfold PiecesDisjoint at h9 ⊢; rwa [← hp]
  · rw [← hc]
    have hi : chartInterface x P (finiteChartCode x P c.key.requests m c.groups).key.requests m' =
        chartInterface x P (finiteChartCode x P c.key.requests m c.groups).key.requests m := by
      funext q
      change chartInterface x P c.key.requests m' q = chartInterface x P c.key.requests m q
      unfold chartInterface; rw [hp]
    have hi' : chartInterface x P c.key.requests m' = chartInterface x P c.key.requests m := hi
    change finiteChartCode x P c.key.requests m' c.groups = finiteChartCode x P c.key.requests m c.groups
    unfold finiteChartCode transportRows
    simp only [hi']

theorem coordinates_alike : chartCoordinates c.key x P m = chartCoordinates c.key x P m' := by
  unfold chartCoordinates mosaicCoordinates mosaicFirstValue mosaicInner mosaicOuter
  simp only [pieces_alike h x P]

theorem sweep_alike (i : ℕ) : actualSweep x P c.key.requests m i = actualSweep x P c.key.requests m' i := by
  unfold actualSweep; rw [pieces_alike h x P]

theorem scales_alike : finiteScales c x P m = finiteScales c x P m' := by
  unfold finiteScales
  simp only [coordinates_alike h x P, sweep_alike h x P]

theorem atom_alike (b : Fin c.blocks) : actualBlockAtom c b x P m = actualBlockAtom c b x P m' := by
  rw [atom_eq, atom_eq, coordinates_alike h x P, funext (sweep_alike h x P)]
  simp only [actualChunkRuns, pieces_alike h x P]

theorem pair_alike (b : Fin c.blocks) (r : LocalReading c b) : actualBlockPair c b x P m r = actualBlockPair c b x P m' r := by
  have hs : actualBlockSeeds c b x P m = actualBlockSeeds c b x P m' := by
    refine K20.seeds_congr (atom_alike h x P b) rfl ?_
    unfold P2243.plainSeeds actualBlockDisk
    simp only [atom_alike h x P, pieces_alike h x P]
  unfold actualBlockPair
  rw [atom_alike h x P, hs]

end seeds

/-! The area marks. -/

section area
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (w : Tape M) (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks)

theorem agree_corner (h : ℕ) : P1115.Agree h w (ST1.cornerMarks _,w.2) t := by
  have hd : ∀ a, callerData M t a w = callerData M t a (ST1.cornerMarks _,w.2) := by
    intro a
    have h1 := tapeData_marks (t := t) (P1115.prefixChart (Encodable.encode ([.terminal a .start] : MosaicRequests))) w
    have h2 := data_of_tapeData h1 (.terminal (a.take a.length) .start) (by
      rw [P1115.prefixChart_requests]
      exact P1115.mem_prefixes (q := .terminal a .start) (by simp [mosaicRequests]) le_rfl)
    simpa only [MosaicRequest.address, List.take_length] using h2
  refine ⟨fun q _ => hd _, fun q _ => ?_, fun q _ i _ => congrArg Prod.fst (hd _)⟩
  have h1 : mosaicCaller (tapeAt M t w) q.address = mosaicCaller (tapeAt M t (ST1.cornerMarks _,w.2)) q.address :=
    congrArg Prod.fst (hd _)
  unfold P1115.sourceOk
  rw [h1]
  cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,w.2)) q.address <;> exact Iff.rfl

theorem realized_corner : c.Realized (tapeAt M t w) P m ↔ c.Realized (tapeAt M t (ST1.cornerMarks _,w.2)) P m := by
  have h1 := P1115.admissible_congr (agree_corner (t := t) w c.key.requests) P m
  have hp := pieces_of_tapeData (tapeData_marks (t := t) c w) P m
  have h2 : P536.codeOf P c.key.requests (tapeAt M t w) m = P536.codeOf P c.key.requests (tapeAt M t (ST1.cornerMarks _,w.2)) m := by
    unfold P536.codeOf
    rw [hp, List.map_map]
    refine congrArg (fun l => (⟨k,M,t,l⟩ : P536.Code)) (List.map_congr_left fun p _ => ?_)
    have hb : P536.freshBit (tapeAt M t w) p = P536.freshBit (tapeAt M t (ST1.cornerMarks _,w.2)) (conv w (ST1.cornerMarks _,w.2) p) :=
      congrArg (fun o : Option (FanCaller (ST1.representative M)) =>
        (o.map fun c : FanCaller (ST1.representative M) => c.fresh).getD false) (mosaicCaller_marks (t := t) w (ST1.cornerMarks _,w.2) rfl _)
    exact congrArg (fun s => P536.withBit (tapeAt M t w) s p) hb
  have h3 := P536.chartCode_congr (G := c.groups) h2 (P536.chartKeys_marks (M := M) (t := t) w c.key.requests)
  unfold FiniteChartCode.Realized
  rw [h1, h3]

theorem scales_corner : finiteScales c (tapeAt M t w) P m = finiteScales c (tapeAt M t (ST1.cornerMarks _,w.2)) P m := by
  have h := tapeData_marks (t := t) c w
  have e1 : (chartCoordinates c.key (tapeAt M t (ST1.cornerMarks _,w.2)) P m).elapsed = (chartCoordinates c.key (tapeAt M t w) P m).elapsed := by
    funext i
    change ((pieceWithSweep (finiteMosaicPieces _ P c.key.requests m) i).map (fun p => p.last-p.first)).getD 0 =
      ((pieceWithSweep (finiteMosaicPieces _ P c.key.requests m) i).map (fun p => p.last-p.first)).getD 0
    rw [pieces_of_tapeData h, withSweep_conv]
    cases pieceWithSweep (finiteMosaicPieces (tapeAt M t w) P c.key.requests m) i <;> rfl
  unfold finiteScales
  simp only [chartY_congr h P m, e1, actualSweep_congr h P m]

theorem pair_corner (b : Fin c.blocks) (r : LocalReading c b) :
    actualBlockPair c b (tapeAt M t w) P m r = actualBlockPair c b (tapeAt M t (ST1.cornerMarks _,w.2)) P m r := by
  have h := tapeData_marks (t := t) c w
  have ha : actualBlockAtom c b (tapeAt M t (ST1.cornerMarks _,w.2)) P m = actualBlockAtom c b (tapeAt M t w) P m :=
    congrFun (congrArg Prod.fst (rawChartKey_congr h P m)) b
  have hs : actualBlockSeeds c b (tapeAt M t (ST1.cornerMarks _,w.2)) P m = actualBlockSeeds c b (tapeAt M t w) P m := by
    refine K20.seeds_congr ha rfl (funext fun i => ?_)
    unfold P2243.plainSeeds
    rw [blockDisk_congr h b P m i]
    cases actualBlockDisk c b (tapeAt M t w) P m i with
    | none => rfl
    | some D => dsimp only; cases joinedDisk D.filling.2 <;> rfl
  unfold actualBlockPair
  rw [ha, hs]

end area

/-- **Chart events, axes and payloads are blind** for the area marks and for the unused seeds. -/
theorem blind : Blind := by
  rintro c P r ⟨k,⟨⟨M,a⟩,u⟩,t⟩ m
  have h := alike_used c m
  refine ⟨fun bound => ?_, ?_⟩
  · have h1 : c.Realized (tapeAt M t (a,u)) P m ↔ c.Realized (tapeAt M t (ST1.cornerMarks _,u)) P (usedMarks c m) :=
      (realized_corner (a,u) c P m).trans ⟨realized_alike h _ P, realized_alike h.symm _ P⟩
    exact and_congr Iff.rfl h1
  · refine Prod.ext ?_ (funext fun b => ?_)
    · exact (scales_corner (t := t) (a,u) c P m).trans (scales_alike h _ P)
    · exact congrArg Prod.snd ((pair_corner (t := t) (a,u) c P m b (r b)).trans (pair_alike h _ P b (r b)))

end CriticalFK.P593
