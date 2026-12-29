import CriticalFK.P1893Plan
import CriticalFK.P1752Unit

/-! P1987, Gap 7 of the plan P1893: the words of the cut at the blueprint.
x is a chart, k' a key. `placeOf` = the place in the twin of a cut of x; `Drawn` = a blueprint is written with the data of k' in the order in
which the pieces of x follow each other; `Aims` = every reader takes the entry of the target list which it takes in x; `Marked` = the marks m'
stand at the places of k'; `Sound` = what each key of positive reference mass satisfies; `Duel` = charts x_i and keys k'_i with one typical limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1987
open I01 P1402 P1893
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (spots pieceOf isCut outerOf durOf sweepSet)
open P965 (IsCut)

/-- The coordinate q of the key k. -/
abbrev val (c : FiniteChartCode) (k : RawChartKey c) (q : S12.CoordinateKey) : ℤ := firstValue c k.2.2.1 q

/-- Discrepancy (inner minus outer number) of the slice of request number j. -/
def discOf (c : FiniteChartCode) (k : RawChartKey c) (j : ℕ) : ℤ :=
  if h : chunkRank (requests c) j < c.key.schema.chunks then keyDiscrepancy c k ⟨_, h⟩ else 0

/-- Place in the twin of the cut n of the caller a: the sweeps which end before n, with the durations of k', and the designated steps before n. -/
def placeOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (k' : RawChartKey c) (a : S12.Address) (n : ℕ) : ℕ :=
  ∑ j ∈ (sweepSet c).filter (fun j => ∃ r, (requests c)[j]? = some r ∧ r.address = a ∧ (pieceOf c x P m j r).last ≤ n), durOf c k' j +
    ((Finset.range n).filter fun l => ∃ i < (requests c).length, designatedStep x P (requests c) m a i = some l).card

/-- The slices of the ring which the caller a cuts at its step l. -/
def ringAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (l : ℕ) : Finset ℕ :=
  (Finset.range (requests c).length).filter fun i =>
    ∃ r, (requests c)[i]? = some r ∧ P865.isRing r = true ∧ r.address = a ∧ designatedStep x P (requests c) m a i = some l

/-- The slices of the central ring. -/
def midRing (c : FiniteChartCode) : Finset ℕ :=
  (Finset.range (requests c).length).filter fun i => ∃ t u, (requests c)[i]? = some (.central t u)

/-- The first outer number of the slice j in the twin: the slices of the same ring S which lie before it in x. -/
def cutOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (k' : RawChartKey c) (S : Finset ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ S.filter (fun i => ∃ r r', (requests c)[i]? = some r ∧ (requests c)[j]? = some r' ∧
    (pieceOf c x P m i r).outerStop ≤ (pieceOf c x P m j r').outerStart), outerOf c k' i

/-- The runs of a ring S are those of k', slice by slice. -/
structure RingDrawn (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (k' : RawChartKey c) (S : Finset ℕ) (runs : List ℕ) : Prop where
  length : runs.length = ∑ i ∈ S, outerOf c k' i
  sums : ∀ j ∈ S, ((((runs.drop (cutOf c P m x k' S j)).take (outerOf c k' j)).sum : ℕ) : ℤ) = outerOf c k' j + discOf c k' j
  kept : ∀ j ∈ S, ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length), (compiledLayout c b).chunks[i].val = chunkRank (requests c) j →
    (runs.drop (cutOf c P m x k' S j)).take (outerOf c k' j) = (k'.1 b).1.1.2.2 i

/-- **The blueprint B is written with the data of k' in the order of the chart x.** -/
structure Drawn (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) (B : Blueprint) : Prop where
  born : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∃ l, childStep x b = some l ∧ B.born b = placeOf c P m x k' b.dropLast l
  length : ∀ a ∈ callers c, (B.sheet a).steps.length = placeOf c P m x k' a (stopStep c x P m a)
  /-- the word of a sweep -/
  word : ∀ j a t u, (requests c)[j]? = some (.sweep a t u) →
    (((B.sheet a).steps.drop (placeOf c P m x k' a (stp c P m x a t))).take (durOf c k' j)).map (fun e => S08.forgetStep e.1) =
      keyWord c k' (sweepRank (requests c) j)
  /-- a retained sweep, with its fillings -/
  kept : ∀ j a t u, (requests c)[j]? = some (.sweep a t u) → ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length),
    (compiledLayout c b).sweeps[i] = sweepRank (requests c) j →
    ((B.sheet a).steps.drop (placeOf c P m x k' a (stp c P m x a t))).take (durOf c k' j) = List.ofFn fun q => ((k'.1 b).1.1.1.2 i q).2
  bridge : ∀ j a ε, (requests c)[j]? = some (.bridge a ε) → ∃ l e s n n' f, designatedStep x P (requests c) m a j = some l ∧
    (mosaicTrace x a)[l]? = some e ∧ e.step = .bridge s n ∧ (B.sheet a).steps[placeOf c P m x k' a l]? = some (.bridge s n', f) ∧
    (n' : ℤ) = val c k' (.bridge j)
  ring : ∀ j r, (requests c)[j]? = some r → P865.isRing r = true → ∃ l e s runs runs' f, designatedStep x P (requests c) m r.address j = some l ∧
    (mosaicTrace x r.address)[l]? = some e ∧ e.step = .face s runs ∧ (B.sheet r.address).steps[placeOf c P m x k' r.address l]? = some (.face s runs', f) ∧
    RingDrawn c P m x k' (ringAt c P m x r.address l) runs'
  middle : RingDrawn c P m x k' (midRing c) B.runs
  source : ∀ a, (a, 0) ∈ c.key.marks → ((B.sheet a).source : ℤ) = val c k' (.freshMark (Encodable.encode a) 0)
  entry : ∀ a i, (a, i + 1) ∈ c.key.marks → ∃ v : ℕ, (B.sheet a).list[i]? = some v ∧ (v : ℤ) = val c k' (.freshMark (Encodable.encode a) (i + 1))
  /-- a retained terminal -/
  rest : ∀ j a t, (requests c)[j]? = some (.terminal a t) → ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).terminals.length),
    (compiledLayout c b).terminals[i] = j → (B.sheet a).rest = (k'.1 b).2 i
  /-- the two sides of every ring step are nearly equal; the key does not say this of the free sweeps -/
  even : ∀ a ∈ callers c, ∀ e ∈ (B.sheet a).steps, ∀ s runs, e.1 = .face s runs → |(runs.sum : ℝ) - runs.length| ≤ P' ^ (3/4 : ℝ)

/-- The cutoff and the kind of a jump request. -/
def jumpName : MosaicRequest → Option (ℚ × Bool)
  | .bridge _ ε => some (ε, false)
  | .face _ ε | .chunk _ ε _ _ => some (ε, true)
  | _ => none

/-- The ranks of the marks m select the same jumps in the blueprint as in x. -/
def Ranked (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) (B : Blueprint) : Prop :=
  ∀ (j : ℕ) (r : MosaicRequest) (ε : ℚ) (f : Bool), (requests c)[j]? = some r → jumpName r = some (ε, f) →
    ∃ l, designatedStep x P (requests c) m r.address j = some l ∧
      (bigSteps (B.sheet r.address).steps f (ε * P'))[m.2[j]?.getD 0]? = some (placeOf c P m x k' r.address l)

/-- Every reader takes the entry which it takes in x. -/
def Aims (c : FiniteChartCode) (x : PalmSample) (B : Blueprint) (W : Views) : Prop :=
  ∀ a, readsTarget c a → ∃ i v : ℕ, targetPoolIndex x a = some i ∧ (B.sheet (W.birth a)).list[i]? = some v ∧
    (W.view a)[W.target a]? = some (v + 1) ∧
    ∀ i' : ℕ, i' < i → ∀ v' : ℕ, (B.sheet (W.birth a)).list[i']? = some v' → ∀ r : ℕ, (W.view a)[r]? = some (v' + 1) → r = (B.sheet a).source

/-- **The marks m' stand at the places of the key k'**, all in the order of x. -/
structure Marked (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) (m' : MosaicMarks) : Prop where
  rank : m'.2 = m.2
  shape : marksHaveShape (requests c) m'
  window : ∀ r ∈ requests c, ∀ t ∈ r.times, t.Interior m'
  dur : ∀ j ∈ sweepSet c, 0 < durOf c k' j
  outer : ∀ j r, (requests c)[j]? = some r → r.isChunk = true → 0 < outerOf c k' j
  clock : ∀ r ∈ requests c, isCut r = false → ∀ lo hi n, .mark lo hi n ∈ r.times →
    ⌊F05.peelingTime P' * mosaicTime m' (.mark lo hi n)⌋₊ = placeOf c P m x k' r.address (stp c P m x r.address (.mark lo hi n))
  slice : ∀ j a ε t u, (requests c)[j]? = some (.chunk a ε t u) → ∀ l, designatedStep x P (requests c) m a j = some l →
    ⌊((∑ i ∈ ringAt c P m x a l, outerOf c k' i : ℕ) : ℝ) * mosaicTime m' t⌋₊ = cutOf c P m x k' (ringAt c P m x a l) j ∧
    ⌊((∑ i ∈ ringAt c P m x a l, outerOf c k' i : ℕ) : ℝ) * mosaicTime m' u⌋₊ = cutOf c P m x k' (ringAt c P m x a l) j + outerOf c k' j
  middle : ∀ j t u, (requests c)[j]? = some (.central t u) →
    ⌊((∑ i ∈ midRing c, outerOf c k' i : ℕ) : ℝ) * mosaicTime m' t⌋₊ = cutOf c P m x k' (midRing c) j ∧
    ⌊((∑ i ∈ midRing c, outerOf c k' i : ℕ) : ℝ) * mosaicTime m' u⌋₊ = cutOf c P m x k' (midRing c) j + outerOf c k' j
  unit : ∀ r ∈ requests c, isCut r = true → ∀ t ∈ r.times, mosaicTime m' t ≤ 1 ∧ (mosaicTime m t = 1 → mosaicTime m' t = 1)

/-- What each key of positive reference mass satisfies. -/
structure Sound (c : FiniteChartCode) (k : RawChartKey c) : Prop where
  ends : ∀ i < c.key.schema.sweeps, wordEndpoint (keyWord c k i) = (val c k (.sweepLeft i), val c k (.sweepRight i))
  /-- retained sweeps -/
  word : ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length), keyWord c k (compiledLayout c b).sweeps[i] =
    List.ofFn fun q => ((k.1 b).1.1.1.2 i q).1
  deco : ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length) q,
    S08.forgetStep ((k.1 b).1.1.1.2 i q).2.1 = ((k.1 b).1.1.1.2 i q).1 ∧ ((k.1 b).1.1.1.2 i q).2.2.1 = ((k.1 b).1.1.1.2 i q).2.1.child
  /-- retained slices -/
  outer : ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length),
    val c k (.outer (compiledLayout c b).chunks[i].val) = (k.1 b).1.1.2.1 i ∧ 0 < (k.1 b).1.1.2.1 i
  runs : ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length), ((k.1 b).1.1.2.2 i).length = (k.1 b).1.1.2.1 i ∧
    (((k.1 b).1.1.2.2 i).sum : ℤ) = (k.1 b).1.1.2.1 i + keyDiscrepancy c k (compiledLayout c b).chunks[i]
  /-- the rows of a block and its terminal disks; if one of the rows is negative, all disks of the block are the cemetery -/
  rows : ∀ b, (compiledProgram c).eval k.2.2.1 (keyDiscrepancy c k) b = (k.1 b).1.2
  disk : ∀ b : Fin c.blocks, (∀ (i : ℕ) (j : Fin (c.dim b)), c.rows[b][j] = .terminal i → 0 ≤ (k.1 b).1.2 j) →
    ∀ (i : Fin (compiledLayout c b).terminals.length) (j : Fin (c.dim b)), c.rows[b][j] = .terminal (compiledLayout c b).terminals[i] →
      (((k.1 b).2 i).1 : ℤ) = (k.1 b).1.2 j
  /-- the free part leaves the retained places empty -/
  chunk : ∀ j, c.chunkRetained j → k.2.1 j = 0
  sweep : ∀ i : Fin c.key.schema.sweeps, c.sweepRetained i.val → k.2.2.2 i = []

/-- Keys without small relations: the discrepancies are a little smaller than `KeyTypical` asks, and satisfy no fixed linear relation. -/
structure Quiet (c : FiniteChartCode) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) : Prop where
  small : ∀ᶠ j in atTop, ∀ k, ok j k → ∀ i, |(keyDiscrepancy c k i : ℝ)| ≤ P j ^ (5/8 : ℝ)
  free : ∀ v : Fin c.key.schema.chunks → ℤ, v ≠ 0 → ∀ q : ℤ, ∀ᶠ j in atTop, ∀ k, ok j k → ∑ i, v i * keyDiscrepancy c k i ≠ q

/-- Charts x_i of the code c and of one kind, keys k'_i, with the same typical limit s of the scales. -/
structure Duel (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (s : ChartScales) (J : ℕ → ℕ) (M : ℕ → MosaicMarks)
    (X : ℕ → PalmSample) (J' : ℕ → ℕ) (K : ℕ → RawChartKey c) : Prop where
  chart : Approach c bound P ok s J M X
  kind : ∀ i j, SameKind c (P (J i)) (M i) (X i) (P (J j)) (M j) (X j)
  firm : Firm c (fun i => P (J i)) M X
  code : ∀ i, codeAt c (P (J i)) (M i) (X i) = c
  proper : ∀ i, H22.IsProper (spots c (X i) (P (J i)) (M i))
  late : Tendsto J' atTop atTop
  good : ∀ i, KeyFine c (P (J' i)) (K i) ∧ ok (J' i) (K i)
  near : Tendsto (fun i => keyScales c (P (J' i)) (K i)) atTop (𝓝 s)

/-- The cuts, jumps and slices of the map y stand at the places of k'. -/
structure Echo (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) (m' : MosaicMarks) (y : PalmSample) : Prop where
  cut : ∀ a ∈ callers c, ∀ t, IsCut c.key.requests a t → stp c P' m' y a t = placeOf c P m x k' a (stp c P m x a t)
  jump : ∀ a i l, designatedStep x P (requests c) m a i = some l → designatedStep y P' (requests c) m' a i = some (placeOf c P m x k' a l)
  stop : ∀ a ∈ callers c, stopStep c y P' m' a = placeOf c P m x k' a (stopStep c x P m a)
  slice : ∀ j r, (requests c)[j]? = some r → P865.isRing r = true → ∀ l, designatedStep x P (requests c) m r.address j = some l →
    (pieceOf c y P' m' j r).outerStart = cutOf c P m x k' (ringAt c P m x r.address l) j ∧
    (pieceOf c y P' m' j r).outerStop = cutOf c P m x k' (ringAt c P m x r.address l) j + outerOf c k' j
  middle : ∀ j t u, (requests c)[j]? = some (.central t u) →
    (pieceOf c y P' m' j (.central t u)).outerStart = cutOf c P m x k' (midRing c) j ∧
    (pieceOf c y P' m' j (.central t u)).outerStop = cutOf c P m x k' (midRing c) j + outerOf c k' j
  blue : palmBlue y = ∑ i ∈ midRing c, outerOf c k' i

end CriticalFK.P1987
