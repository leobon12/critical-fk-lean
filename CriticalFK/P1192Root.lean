import CriticalFK.P1192Chain
import CriticalFK.P865Central
import CriticalFK.P881Base
import CriticalFK.P1311Birth
import CriticalFK.P562Scales

/-! P1192, gap 2, finite part: the perimeters of the two roots and the marked labels are read from
the scales of a chart, and the state at a root is a fresh one: its arc is the whole rim. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1192
open I01 P564 P865

theorem filter_rank {α : Type} (f : α → Bool) (l : List α) {i : ℕ} {r : α} (h : l[i]? = some r) (hr : f r = true) :
    (l.filter f)[((l.take i).filter f).length]? = some r := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have : l.filter f = (l.take i).filter f ++ l[i] :: (l.drop (i+1)).filter f := by
    conv_lhs => rw [← List.take_append_drop i l, List.filter_append, List.drop_eq_getElem_cons hi,
      List.filter_cons_of_pos hr]
  rw [this]; simp

theorem chunk_value {x : PalmSample} {P : ℝ} {m : MosaicMarks} {h i r}
    (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) :
    pieceWithChunk (finiteMosaicPieces x P h m) (chunkRank (mosaicRequests h) i) =
      some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  have hp : (finiteMosaicPieces x P h m).map (·.request) = mosaicRequests h := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, P865.pieces_get, P865.pieceAt]
    cases (mosaicRequests h)[i]? with
    | none => rfl
    | some r => simp [request_eq]
  have h1 : (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
    rw [P865.pieces_get, P865.pieceAt, hi]; rfl
  have h2 := filter_rank (fun p : MosaicPiece x => p.request.isChunk) _ h1 (by rw [request_eq]; exact hr)
  rw [← h2]
  congr 1
  rw [← hp, chunkRank, ← List.map_take, List.filter_map, List.length_map]
  rfl

/-- A first coordinate of the scales, by its key. -/
def coordinate (c : FiniteChartCode) (k : S12.CoordinateKey) (s : ChartScales) : ℝ :=
  s.1 (c.key.schema.first.idxOf k)

/-- Perimeter of the central loop, read from the scales. -/
def blueOf (c : FiniteChartCode) (s : ChartScales) : ℝ :=
  ∑ i ∈ centrals (mosaicRequests c.key.requests),
    coordinate c (.outer (chunkRank (mosaicRequests c.key.requests) i)) s

def markOf (c : FiniteChartCode) (a : S12.Address) (n : ℕ) (s : ChartScales) : ℝ :=
  coordinate c (.freshMark (Encodable.encode a) n) s

theorem coordinate_continuous (c : FiniteChartCode) (k : S12.CoordinateKey) : Continuous (coordinate c k) :=
  (continuous_apply _).comp continuous_fst

theorem blueOf_continuous (c : FiniteChartCode) : Continuous (blueOf c) :=
  continuous_finsetSum _ fun _ _ => coordinate_continuous c _

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem coordinate_read {k : S12.CoordinateKey} (h : k ∈ c.key.schema.first) :
    coordinate c k (finiteScales c x P m) = ((match k with
      | .freshMark birth j => birthMarkValue x ((Encodable.decode birth).getD [],j)
      | a => mosaicFirstValue x P c.key.requests m a : ℤ) : ℝ) / P := by
  have hi := List.idxOf_lt_length_iff.mpr h
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = k := List.getElem_idxOf hi
  simp only [coordinate, finiteScales, hi, dite_true, chartCoordinates]
  rw [he]
  cases k <;> rfl

theorem mark_read {a : S12.Address} {n : ℕ} (h : (a,n) ∈ c.key.marks) :
    markOf c a n (finiteScales c x P m) = (birthMarkValue x (a,n) : ℝ) / P := by
  have hk : S12.CoordinateKey.freshMark (Encodable.encode a) n ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(a,n),h,rfl⟩)
  rw [markOf, coordinate_read hk]
  simp

theorem blue_read (hc : c.Realized x P m) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    blueOf c (finiteScales c x P m) = (palmBlue x : ℝ) / P := by
  have h := (central_lengths (adm_of hc.1) hp).1
  rw [blueOf, show (palmBlue x : ℝ) = ((palmBlue x : ℤ) : ℝ) by simp, ← h, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨t, u, ht⟩ := mem_centrals.mp hi
  have hk : S12.CoordinateKey.outer (chunkRank (mosaicRequests c.key.requests) i) ∈ c.key.schema.first :=
    P881.key_mem ht (by simp [requestCoordinates]) (by simp)
  rw [coordinate_read hk]
  simp only [mosaicFirstValue, chunk_value ht (by rfl : (MosaicRequest.central t u).isChunk = true)]
  simp [outerAt, pieceAt, ht]

/-! ### The state at a root -/

/-- The two roots. -/
def IsRoot (a : S12.Address) : Prop := a = [] ∨ a = [0]

def rootSize (x : PalmSample) (a : S12.Address) : ℕ := if a = [] then palmBlue x else palmRed x

theorem root_caller {a : S12.Address} (ha : IsRoot a) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    ∃ D : EmbeddedDisk (ST1.representative x.2.1.1.1), mosaicCaller x a = some (freshCaller x.2.1 D true) ∧
      finiteCaller x a = some (freshCaller x.2.1 D true) ∧ D.filling.1 = rootSize x a ∧ D.boundary.Nodup := by
  have h := P874.central_split x hp
  rcases ha with rfl | rfl
  · have h1 : finiteCaller x [] = some (freshCaller x.2.1 pair.1 true) := by simp [finiteCaller, hp]
    exact ⟨pair.1, by simp [mosaicCaller, hp], h1, by simp [rootSize, h.2.1],
      P656.boundary_nodup _ (P505.finiteCaller_injective _ _ h1)⟩
  · have h1 : finiteCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by simp [finiteCaller, hp, descendCaller]
    exact ⟨pair.2, by simp [mosaicCaller, hp, descendMosaicCaller], h1, by simp [rootSize, h.2.2.1],
      P656.boundary_nodup _ (P505.finiteCaller_injective _ _ h1)⟩

/-- Limit data of a root. -/
def rootFrame (a : S12.Address) (r : ℝ) : EntryFrame := ⟨true,true,true,(none,0),r,a,0,1,0,1⟩

theorem rootFrame_arc (a : S12.Address) (r : ℝ) : (rootFrame a r).Arc := by
  simp [EntryFrame.Arc, EntryFrame.stop, rootFrame]

theorem root_near {a : S12.Address} (ha : IsRoot a) {pair} (hp : embeddedCut (markedLoop x) = some pair)
    {r ε : ℝ} (hε : 0 < ε) (h0 : 0 < rootSize x a) (h : |(rootSize x a : ℝ) / P - r| < ε) :
    ∃ v, birthPoint a x P m = some v ∧ PointNear ε P x v (rootFrame a r) := by
  obtain ⟨D,h1,-,h2,h3⟩ := root_caller ha hp
  let d := freshCaller x.2.1 D true
  have hrim : d.originalRim = D.boundary.rotate d.sourceIndex := rfl
  have hlen : (D.boundary.rotate d.sourceIndex).length = rootSize x a := by
    rw [List.length_rotate, P656.boundary_length, h2]
  have hnd : (D.boundary.rotate d.sourceIndex).Nodup := List.nodup_rotate.mpr h3
  have h0' : (rootSize x a : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨(d,D.boundary.rotate d.sourceIndex),by simp [birthPoint, h1, d, freshCaller],rfl,rfl,?_,
    ⟨d,h1,rfl,rfl,rfl⟩,0,rootSize x a,0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hlen, rootFrame] using h
  · simp only [hrim, hlen]; omega
  · simp only [hlen]; omega
  · intro i b _ hb
    dsimp only at hb
    have hi := (List.getElem?_eq_some_iff.mp hb).1
    have : b ∈ D.boundary := List.mem_rotate.mp (List.mem_of_getElem? hb)
    exact ⟨fun _ => ⟨Nat.zero_le _,by omega⟩,fun _ => this⟩
  · intro i b _ hb
    dsimp only at hb
    rw [Nat.zero_add] at hb
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hb
    simp only [hrim, Nat.zero_add]
    exact hnd.idxOf_getElem _ hi
  · simpa [rootFrame] using hε
  · simpa [hrim, hlen, rootFrame, h0'] using hε
  · simpa [rootFrame] using hε
  · simpa [hrim, hlen, rootFrame, h0'] using hε

/-- A label of the pool of a root is the value of the mark over the perimeter. -/
theorem root_label {a : S12.Address} (ha : IsRoot a) {pair} (hp : embeddedCut (markedLoop x) = some pair)
    (k : ℕ) : poolLabel x a k = (birthMarkValue x (a,k+1) : ℝ) / rootSize x a := by
  obtain ⟨D,h1,-,h2,h3⟩ := root_caller ha hp
  have hlen : (freshCaller x.2.1 D true).originalRim.length = rootSize x a := by
    simp only [freshCaller, List.length_rotate]; rw [P656.boundary_length, h2]
  simp only [poolLabel, labelIn, h1, Option.map_some, Option.getD_some, rimPlace, hlen, birthMarkValue]
  cases (freshCaller x.2.1 D true).targetAt x.2.1 k <;> simp

end CriticalFK.P1192
