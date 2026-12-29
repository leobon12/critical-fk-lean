import CriticalFK.P1751Plan
import CriticalFK.P1302Codes

/-! H22 (reader of the plans P1751 and P1752). Two repairs.
1. The good event gets two more clauses, `Closed` (P1751Defs) and `Tight`: no caller and no designated jump is left without a
terminal, and every designated jump has a sweep in front of it. Then the order of the pieces is syntax, the parity fault of
`P1752.Gap3` is gone and `P1751.Gap8` is empty.
2. `poolLen` also counts the target of a caller which is not the first of its list, even if it is kept whole: its interface shows
this target, but no coordinate records it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.H22
open I01 P1299 P1402
open P1751 (requests piecesOf Closed rimLen recorded hiddenMass NPart npart npMass Even keyPart callerSizes AtKeys unitWeight Hidden)

/-- In front of every designated jump lies a sweep of the same caller which ends at a designated jump, at this step. -/
def Tight {x : PalmSample} (l : List (MosaicPiece x)) : Prop :=
  ∀ p ∈ l, p.request.isJump = true → ∃ q ∈ l, (∃ t i, q.request = .sweep p.request.address t (.beforeJump i)) ∧ q.last = p.first

/-- The proposed text of `P1300.Balanced`. Last clause: the red root belongs to the chart;
without it a chart could leave out the whole red disk when this disk has no triangle. -/
def Balanced (c : FiniteChartCode) (P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  P1300.Balanced c P x m ∧ Closed c P m x ∧ Tight (piecesOf c P m x) ∧ [0] ∈ P1302.callers c

def Whole (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop :=
  c.Realized x P m ∧ Balanced c P x m

/-- `P1300.mapsAt` and `P1300.markCell` with the repaired event. -/
def mapsAt (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) (m : MosaicMarks) : Set PalmSample :=
  {x | (c.Realized x P m ∧ Balanced c P x m) ∧ rawChartKey c x P m = k}
def markCell (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) : Set MosaicMarks :=
  {m | boundedChartMarks c bound m ∧ pairLaw P (mapsAt c P k m) ≠ 0}

/-- `P1402.FixedMarks`, word for word, for the repaired event. -/
def FixedMarks : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (β : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧
    Full c P U ∧ ContinuousOn β U ∧ (∀ s ∈ U, 0 ≤ β s) ∧
    ∀ s ∈ U, ∀ K > 0, ∀ δ > 0, ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, KeyFine c (P j) k ∧ ok j k →
      (keyPair c (P j) k).1 ∈ V → keyPair c (P j) k ∈ tube (chunkScale c) K →
      ∀ m ∈ markCell c bound (P j) k,
        |(pairLaw (P j)).real (mapsAt c (P j) k m) -
          β (keyPair c (P j) k).1 * gaussRatio (chunkScale c (keyPair c (P j) k).1) (keyPair c (P j) k).2 *
            (P1300.markUnit c (P j) * weight c (P j) k)| ≤ δ * (P1300.markUnit c (P j) * weight c (P j) k)

/-- The interface of the caller a shows its target: a request reads it, or a inherits the list of an earlier caller b. -/
def Shows (c : FiniteChartCode) (a b : S12.Address) : Prop := P1302.readsTarget c a ∨ a ≠ b

/-- Number of entries of the target list of the birth b which the chart shows. -/
def poolLen (c : FiniteChartCode) (x : PalmSample) (b : S12.Address) : ℕ :=
  ((P1302.callers c).filterMap fun a =>
    if poolBirth x a = b ∧ Shows c a b then (targetPoolIndex x a).map (· + 1) else none).foldr max 0

/-- The entries themselves, as slots of the rim of the birth; and the length of this rim. -/
def pool (c : FiniteChartCode) (x : PalmSample) (b : S12.Address) : Option (ℕ × List ℕ) :=
  if poolBirth x b = b then some (rimLen x b, (List.range (poolLen c x b)).map fun j =>
    ((mosaicCaller x b).bind fun d => (d.targetAt x.2.1 j).map fun t => d.originalRim.idxOf t).getD 0) else none

/-- Everything which a whole chart sees of the map. -/
abbrev FullCode := P1302.ChartOutcome × List (Option (ℕ × List ℕ))
def full (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : FullCode :=
  (P1302.chartCode c x P m, (P1302.callers c).map (pool c x))

/-- The whole charts with the same data. -/
def cls (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Set PalmSample :=
  {y | Whole c P m y ∧ full c P m y = full c P m x}

def Live (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop :=
  Whole c P m x ∧ pairLaw P (cls c P m x) ≠ 0

/-- Sides of the designated jumps and places of all pieces in their callers. -/
def layout (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : List (List F14.Side × ℕ) :=
  (piecesOf c P m x).map fun p => (if p.request.isJump then p.events.map fun e => e.step.side else [], p.first)

def hidden (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Hidden :=
  (layout c P m x, (P1302.callers c).map (pool c x))

/-- Exact weight of the data of a whole chart. -/
def fullMass (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : ℝ≥0∞ :=
  P1302.chartMass P (P1302.chartCode c x P m) * hiddenMass c (hidden c P m x)

/-- Perimeters of whole charts follow the scales. -/
def Sizes (c : FiniteChartCode) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales)
    (σ : ℕ → ChartScales → ℝ) : Prop :=
  (∀ i, ContinuousOn (σ i) U ∧ ∀ s ∈ U, 0 < σ i s) ∧
    AtKeys c P ok U fun δ j k => ∀ m x, Live c (P j) m x → rawChartKey c x (P j) m = k →
      ∀ (i n : ℕ), (callerSizes c (P j) m x)[i]? = some n → |(n : ℝ) / P j - σ i (keyPair c (P j) k).1| ≤ δ

/-- Hidden data which occur with the key k at the marks m. -/
def hiddenOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (k : RawChartKey c) : Set Hidden :=
  {h | ∃ x, Live c P m x ∧ rawChartKey c x P m = k ∧ hidden c P m x = h}
def hiddenSum (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (k : RawChartKey c) : ℝ≥0∞ :=
  ∑' h : hiddenOf c P m k, hiddenMass c h

/-- With `Tight` a chart has at least as many sweeps before jumps as jumps on each clock: the marks do not enter, since the two new
clauses read the pieces only. (So `P1752.key_same` keeps its proof.) -/
theorem same_marks {c : FiniteChartCode} {P : ℝ} {x : PalmSample} {m m' : MosaicMarks}
    (h : finiteMosaicPieces x P c.key.requests m' = finiteMosaicPieces x P c.key.requests m) :
    (Closed c P m' x ↔ Closed c P m x) ∧ (Tight (piecesOf c P m' x) ↔ Tight (piecesOf c P m x)) := by
  unfold Closed piecesOf
  rw [h]
  exact ⟨Iff.rfl, Iff.rfl⟩

end CriticalFK.H22
