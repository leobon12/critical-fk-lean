import CriticalFK.P1983Rings
import CriticalFK.P1983Cover
import CriticalFK.P1971Pieces

/-! P1983: a map which shows the requests in the order of a good chart is a good chart (`Order'`: `P1893.Order` with the clause `Unit`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1983
open I01 S03 P873 P865
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P1752 (isCut)
open P1598 (rq pc pc_request pc_mem mem_pc pc_get)
open P1893 (Draft Parallel stp)

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

theorem cut_ring {r : MosaicRequest} (h : isCut r = true) (hJ : r.isJump = true) : isRing r = true := by
  cases r <;> first | rfl | (cases h; done) | (cases hJ; done)

theorem lay_y (H : Parallel c P m x P' m' y) (D : Draft c P m x) (U : Unit c m m') (hP : 1 < P')
    (hu : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) (hb : 0 < palmBlue y) : Lay c P' m' y where
  valid := fun i r hi => valid_y H D U hP hu hi
  sep := fun i r j s hi hj hij => sep_y H D hi hj hij
  live := fun a ha => live_y H ha
  blue := hb
  nil := nil_mem D
  red := D.2.2.1.2.2.2
  term := fun a ha => by
    obtain ⟨t, ht⟩ := D.2.2.1.2.1.1 a ha
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
    exact ⟨j, t, hj⟩
  kid := fun a s h => by
    obtain ⟨i, r, hi, hr, ha, -, h2⟩ := kid_xy H D h
    exact ⟨i, r, hi, hr, ha, h2⟩
  inj := fun a s s' h h' he => kids_ne H D h h' he
  closed := fun i r hi hr => by
    obtain ⟨s, h1, -, h2⟩ := closed_xy H D hi hr
    exact ⟨s, h1, h2⟩
  once := fun i r j s hi hj hij hr hs ha hf => by
    obtain ⟨h1, h2⟩ := once_y H D hi hj hij hr hs ha hf
    exact ⟨cut_ring h1 hr, cut_ring h2 hs⟩
  nogap := nogap_y H D
  ring := fun i r hi hR e he s runs hs => ring_y H D U hi hR he hs
  central := central_y H D U

theorem pairwise_pc {R : MosaicPiece y → MosaicPiece y → Prop} (h : ∀ i r j s, (rq c)[i]? = some r → (rq c)[j]? = some s → i ≠ j →
    R (pc c y P m i r) (pc c y P m j s)) : (finiteMosaicPieces y P c.key.requests m).Pairwise R := by
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
  have get : ∀ {k} (hk : k < (finiteMosaicPieces y P c.key.requests m).length), ∃ r, (rq c)[k]? = some r ∧
      (finiteMosaicPieces y P c.key.requests m)[k] = pc c y P m k r := by
    intro k hk
    have h1 := List.getElem?_eq_getElem hk
    rw [pieces_get, pieceAt] at h1
    obtain ⟨r, h2, h3⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨r, h2, h3.symm⟩
  obtain ⟨r, h1, h2⟩ := get hi
  obtain ⟨s, h3, h4⟩ := get hj
  rw [h2, h4]
  exact h i r j s h1 h3 hij.ne

/-- What the last clause of a mosaic reads of an instruction depends on the request only. -/
def tag (r : MosaicRequest) (i : ℕ) : ℕ × Bool :=
  match r with
  | .fresh a | .sweep a _ _ | .bridge a _ | .face a _ => (Encodable.encode a, false)
  | .chunk _ _ _ _ | .central _ _ => ((S12.MosaicInstruction.chunk i 0 0).polygon, false)
  | .terminal a _ => (Encodable.encode a, true)

theorem tag_eq {w : PalmSample} {Q : ℝ} {n : MosaicMarks} (i : ℕ) (r : MosaicRequest) :
    (((pc c w Q n i r).instruction Q n i).polygon, ((pc c w Q n i r).instruction Q n i).isTerminal) = tag r i := by
  unfold MosaicPiece.instruction MosaicPiece.polygon
  rw [pc_request]
  cases r <;> rfl

theorem tags (w : PalmSample) (Q : ℝ) (n : MosaicMarks) (i : ℕ) :
    ((finiteMosaic w Q c.key.requests n).schedule[i]?).map (fun o : S12.MosaicInstruction => (o.polygon, o.isTerminal)) =
      ((rq c)[i]?).map fun r => tag r i := by
  change ((List.map (fun q : MosaicPiece w × ℕ => q.1.instruction Q n q.2) (List.zipIdx _))[i]?).map _ = _
  rw [List.getElem?_map, List.getElem?_zipIdx, pieces_get, pieceAt]
  cases h : (rq c)[i]? with
  | none => rfl
  | some r => exact congrArg some (by simpa using tag_eq (c := c) (w := w) (Q := Q) (n := n) i r)

theorem reuse_y (h : (finiteMosaic x P c.key.requests m).NoTerminalReuse) : (finiteMosaic y P' c.key.requests m').NoTerminalReuse := by
  have hs : ∀ i, _ = _ := fun i => (tags (c := c) y P' m' i).trans (tags (c := c) x P m i).symm
  have hl : (finiteMosaic y P' c.key.requests m').schedule.length = (finiteMosaic x P c.key.requests m).schedule.length := by
    simp [finiteMosaic, finiteMosaicPieces]
  exact P1971.reuse_congr hs hl h

theorem interior_y (hP : 1 < P') (hv : ∀ i r, (rq c)[i]? = some r → (pc c y P' m' i r).Valid P' (rq c) m') :
    (finiteMosaic y P' c.key.requests m').Interior := by
  intro op ho
  change op ∈ (finiteMosaicPieces y P' c.key.requests m').zipIdx.map (fun q => q.1.instruction P' m' q.2) at ho
  obtain ⟨⟨p, i⟩, hm, rfl⟩ := List.mem_map.1 ho
  have hm := List.mem_zipIdx_iff_getElem?.1 hm
  change (finiteMosaicPieces y P' c.key.requests m')[i]? = some p at hm
  rw [pieces_get, pieceAt] at hm
  obtain ⟨r, h2, rfl⟩ := Option.map_eq_some_iff.1 hm
  exact read_interior (P33.peelingTime_pos hP) (hv i r h2)

theorem prefix_mem (h0 : [] ∈ callers c) {r : MosaicRequest} (hr : r ∈ rq c) (j : ℕ) : r.address.take j ∈ callers c := by
  by_cases h : r.address.take j = []
  · rw [h]; exact h0
  · exact P1596.mem_callers.2 ⟨r, hr, P1596.mem_ancestors.2 ⟨List.take_prefix _ _, .inl h⟩⟩

theorem admissible_y (H : Parallel c P m x P' m' y) (D : Draft c P m x) (hP : 1 < P') (L : Lay c P' m' y) :
    finiteMosaicAdmissible y P' c.key.requests m' := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -, -⟩ := D.1
  refine ⟨H.shape, fun p hp => ?_, pairwise_pc L.sep, ?_, interior_y hP L.valid, mosaic_ordered _ _ _ _, reuse_y h7, h8, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, r, hi, rfl, -⟩ := mem_pc hp
    exact L.valid i r hi
  · refine eq_univ_of_forall fun q => ?_
    have hq : q ∈ Region c P' m' y := L.cover ▸ mem_univ q
    obtain ⟨i, r, hi, hq⟩ := hq
    exact mem_iUnion₂.2 ⟨_, pc_mem hi, hq⟩
  · exact pairwise_pc fun i r j s hi hj hij => (apart_of_stuff (L.apart hi hj hij)).1
  · intro p hp a t hr
    obtain ⟨i, r, hi, rfl, h⟩ := mem_pc hp
    obtain rfl := h.symm.trans hr
    exact L.alive hi
  · exact pairwise_pc fun i r j s hi hj hij => (apart_of_stuff (L.apart hi hj hij)).2
  · intro r hr s hs i _ j _ d e hd he hk
    by_contra hne
    exact L.keys (prefix_mem L.nil hr i) (prefix_mem L.nil hs j) hne d e hd he hk

/-- The marks at the births are the same. -/
theorem marks_y (H : Parallel c P m x P' m' y) : chartMarkKeys y c.key.requests = chartMarkKeys x c.key.requests := by
  unfold chartMarkKeys
  congr 1
  refine List.flatMap_congr fun q hq => ?_
  have hc : q.address ∈ callers c := P1597.mem_callers.2 ⟨q, hq, .refl⟩
  have key : readsTarget c q.address → callerMarkKeys y q.address = callerMarkKeys x q.address := by
    intro h
    unfold callerMarkKeys
    rw [H.index _ h, H.kind.birth _ hc]
  split
  · rfl
  · rfl
  · rename_i h1 h2
    exact key ⟨q, hq, rfl, fun h => h1 _ h, fun t u h => h2 t u h⟩

/-- `P1893.Order` with the clause on the ring marks. -/
theorem Order'_of : Order' := by
  intro c _ P P' _ hP' m x m' y D H U hS hf hb hw hA hu
  have L := lay_y H D U hP' hu hb
  exact ⟨admissible_y H D hP' L, D.2.1.trans (marks_y H).symm, ⟨⟨hS, D.2.2.1.1.2.1, nogap_y H D, closed_y H D, tight_y H D, D.2.2.1.2.2.2⟩, closed_y H D, tight_y H D, D.2.2.1.2.2.2⟩,
    hf, hb, hw, hA, hu⟩

end CriticalFK.P1983
