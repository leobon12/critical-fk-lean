import CriticalFK.P1335Algebra
import CriticalFK.P1335Slice
import CriticalFK.P1335Mark
import CriticalFK.P1681Generic

/-! P1335: the coordinates `e` of a chart as differences of ring readings, and measurability of these readings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01 P564

/-! ## The request of a chunk coordinate -/

theorem chunk_request (h : ℕ) : ∃ n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest,
    (Function.Injective fun a => (n a).1) ∧ ∀ a, (mosaicRequests h)[(n a).1]? = some (n a).2 ∧ (n a).2.isChunk = true ∧
      ∀ x P m, pieceWithChunk (finiteMosaicPieces x P h m) a = some (readMosaicPiece x P (mosaicRequests h) m (n a).1 (n a).2) := by
  set L := (mosaicRequests h).zipIdx.filter fun q => q.1.isChunk with hL
  have e : ∀ x P m, (finiteMosaicPieces x P h m).filter (fun p => p.request.isChunk) =
      L.map fun q => readMosaicPiece x P (mosaicRequests h) m q.2 q.1 := by
    intro x P m
    unfold finiteMosaicPieces
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun q _ => ?_
    simp only [Function.comp, P562.readMosaicPiece_request]
  have hlen : L.length = (mosaicSchema (mosaicRequests h)).chunks := by
    change _ = ((mosaicRequests h).filter MosaicRequest.isChunk).length
    have : (mosaicRequests h).filter MosaicRequest.isChunk = L.map Prod.fst := by
      conv_lhs => rw [← List.zipIdx_map_fst 0 (mosaicRequests h)]
      rw [List.filter_map]; rfl
    rw [this, List.length_map]
  have hnd : (L.map Prod.snd).Nodup := by
    refine ((List.filter_sublist).map Prod.snd).nodup ?_
    rw [List.zipIdx_map_snd]; exact List.nodup_range' 
  refine ⟨fun a => ((L[a.1]'(by rw [hlen]; exact a.2)).2, (L[a.1]'(by rw [hlen]; exact a.2)).1), ?_, fun a => ?_⟩
  · intro a b hab
    have h1 := (List.Nodup.getElem_inj_iff hnd (i := a.1) (hi := by rw [List.length_map, hlen]; exact a.2) (j := b.1)
      (hj := by rw [List.length_map, hlen]; exact b.2)).1 (by simpa using hab)
    exact Fin.ext h1
  · have ha : a.1 < L.length := by rw [hlen]; exact a.2
    have h1 := List.mem_filter.1 (List.getElem_mem ha)
    refine ⟨List.mem_zipIdx_iff_getElem?.1 h1.1, h1.2, fun x P m => ?_⟩
    unfold pieceWithChunk
    rw [e, List.getElem?_map, List.getElem?_eq_getElem ha]; rfl

/-- The reading of the ring of a request at a cut. -/
def reading (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) (t : MosaicTime) : ℤ :=
  disc x P r (m.2[i]?.getD 0) (cutAt x P m r (m.2[i]?.getD 0) t)

/-- A chunk coordinate is a difference of two readings. -/
theorem coord_reading {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} (H : finiteMosaicAdmissible x P h m)
    (a : Fin (mosaicSchema (mosaicRequests h)).chunks) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r)
    (hc : r.isChunk = true) (hp : pieceWithChunk (finiteMosaicPieces x P h m) a = some (readMosaicPiece x P (mosaicRequests h) m i r)) :
    (mosaicCoordinates x P h m).e a = reading x P m i r (cuts r).2 - reading x P m i r (cuts r).1 := by
  have h1 := (slice_of hc ((P865.fine_of H).valid i r hr)).value
  change mosaicInner x P h m a - mosaicOuter x P h m a = _
  unfold mosaicInner mosaicOuter
  rw [hp]
  exact h1

theorem reading_start (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : reading x P m i r .start = 0 := by
  unfold reading cutAt disc
  simp only [mosaicTime, mul_zero, Nat.floor_zero]
  cases r <;> simp
  unfold P965.innerBefore
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i _
  simp

theorem cutAt_stop (x : PalmSample) (P : ℝ) (m : MosaicMarks) (r : MosaicRequest) (k : ℕ) : cutAt x P m r k .stop = ringSize x P r k := by
  simp [cutAt, mosaicTime]

/-! ## Measurability -/

theorem runs_congr {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M} {n : S12.Address}
    (h : callerData M t n u = callerData M t n v) (P : ℝ) (κ : ℚ) (l : ℕ) :
    (((mosaicJump (tapeAt M t u) n P κ true l).map fun e => P1311.runsOf e.2.step).getD []) =
      (((mosaicJump (tapeAt M t v) n P κ true l).map fun e => P1311.runsOf e.2.step).getD []) := by
  unfold mosaicJump
  rw [mosaicJumpIndices_congr h]
  cases (mosaicJumpIndices (tapeAt M t v) n P κ true)[l]? with
  | none => rfl
  | some i =>
    exact congrArg (fun q : List (PeelEvent (ST1.representative M)) =>
      (((do let e ← q[i]?; some (i, e)) : Option (ℕ × PeelEvent (ST1.representative M))).map
        fun e => P1311.runsOf e.2.step).getD []) (mosaicTrace_congr h)

theorem ringRuns_congr {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M} {r : MosaicRequest}
    (h : callerData M t r.address u = callerData M t r.address v) (P : ℝ) (l : ℕ) :
    ringRuns (tapeAt M t u) P r l = ringRuns (tapeAt M t v) P r l := by
  cases r with
  | face a ε => exact runs_congr h P ε l
  | chunk a ε t' u' => exact runs_congr h P ε l
  | _ => rfl

theorem ringSize_congr {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M} {r : MosaicRequest}
    (h : callerData M t r.address u = callerData M t r.address v) (P : ℝ) (l : ℕ) :
    ringSize (tapeAt M t u) P r l = ringSize (tapeAt M t v) P r l := by
  unfold ringSize
  rw [ringRuns_congr h]
  cases r <;> rfl

theorem disc_congr {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M} {r : MosaicRequest}
    (h : callerData M t r.address u = callerData M t r.address v) (P : ℝ) (l o : ℕ) :
    disc (tapeAt M t u) P r l o = disc (tapeAt M t v) P r l o := by
  unfold disc
  rw [ringRuns_congr h]
  cases r <;> rfl

theorem rank_measurable (i : ℕ) : Measurable fun m : MosaicMarks => m.2[i]?.getD 0 :=
  (measurable_of_countable fun l : List ℕ => l[i]?.getD 0).comp measurable_snd

theorem cutAt_measurable (x : PalmSample) (P : ℝ) (i : ℕ) (r : MosaicRequest) (t : MosaicTime) :
    Measurable fun m : MosaicMarks => cutAt x P m r (m.2[i]?.getD 0) t :=
  (((measurable_of_countable fun k : ℕ => (ringSize x P r k : ℝ)).comp (rank_measurable i)).mul (mosaicTime_measurable t)).nat_floor

theorem reading_measurable (P : ℝ) (i : ℕ) (r : MosaicRequest) (t : MosaicTime) :
    Measurable fun z : PalmSample × MosaicMarks => reading z.1 P z.2 i r t := by
  refine P1681.glue_one r.address (f := fun x m => reading x P m i r t) (fun x => ?_) fun k M t' u v he => funext fun m => ?_
  · exact (measurable_of_countable fun q : ℕ × ℕ => disc x P r q.1 q.2).comp ((rank_measurable i).prodMk (cutAt_measurable x P i r t))
  · unfold reading cutAt
    rw [ringSize_congr he, disc_congr he]

end CriticalFK.P1335
