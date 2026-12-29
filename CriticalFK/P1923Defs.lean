import CriticalFK.H22Plan
import CriticalFK.P1752Near
import CriticalFK.P1598Birth
import CriticalFK.P865Defs

/-! P1923: the sizes of the callers of a whole chart as linear forms of the first coordinates. Which designated jump cuts off
which child is not syntax of the code (two children of one caller may have different cutoffs): it is read from the numbers of
large jumps in the sweeps, so from the path coordinates of the scales. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1923
open I01 P1402

/-- A linear form of the first coordinates. -/
def lin (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (s : ChartScales) : ℝ := ∑ i, w i * s.1 i

theorem lin_continuous (c : FiniteChartCode) (w : Fin c.firsts → ℝ) : Continuous (lin c w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i.val).comp continuous_fst)

theorem lin_zero (c : FiniteChartCode) (s : ChartScales) : lin c 0 s = 0 := by simp [lin]

theorem lin_add (c : FiniteChartCode) (v w : Fin c.firsts → ℝ) (s : ChartScales) :
    lin c (v + w) s = lin c v s + lin c w s := by
  simp [lin, add_mul, Finset.sum_add_distrib]

/-- The form which reads one coordinate. -/
def keyForm (c : FiniteChartCode) (K : S12.CoordinateKey) : Fin c.firsts → ℝ :=
  fun i => if c.key.schema.first[i] = K then 1 else 0

abbrev outerForm (c : FiniteChartCode) (i : ℕ) : Fin c.firsts → ℝ :=
  keyForm c (.outer (chunkRank (P1752.reqs c) i))

/-- Length of the central ring: the sum of its slices. -/
def centralForm (c : FiniteChartCode) : Fin c.firsts → ℝ := ∑ i ∈ P865.centrals (P1752.reqs c), outerForm c i

/-- The size of the caller a at its birth, if the child b leaves its parent at the jump which the request number J b designates. -/
def birthForm (c : FiniteChartCode) (J : S12.Address → ℕ) (a : S12.Address) : Fin c.firsts → ℝ :=
  if a = [] ∨ a = [0] then centralForm c else match (P1752.reqs c)[J a]? with
    | some (.bridge _ _) => keyForm c (.bridge (J a))
    | some (.face _ _) => outerForm c (J a)
    | some (.chunk _ _ _ _) => ∑ i ∈ P1752.ringOf (P1752.reqs c) (J a), outerForm c i
    | _ => 0

/-- The change of the perimeter of the caller a along all its pieces, without the constants. -/
def ledgerForm (c : FiniteChartCode) (a : S12.Address) : Fin c.firsts → ℝ :=
  ∑ i ∈ Finset.range (P1752.reqs c).length, match (P1752.reqs c)[i]? with
    | some (.sweep b _ _) => if b = a then
        keyForm c (.sweepLeft (sweepRank (P1752.reqs c) i)) + keyForm c (.sweepRight (sweepRank (P1752.reqs c) i)) else 0
    | some (.bridge b _) => if b = a then - keyForm c (.bridge i) else 0
    | some (.face b _) | some (.chunk b _ _ _) => if b = a then outerForm c i else 0
    | _ => 0

/-- J tells for each child which request designates the jump at which it leaves its parent. -/
def Cuts (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (J : S12.Address → ℕ) : Prop :=
  ∀ b ∈ P1302.callers c, b ≠ [] → b ≠ [0] → ∃ r, (P1752.reqs c)[J b]? = some r ∧ r.isJump = true ∧
    r.address = b.dropLast ∧ P1302.childStep x b = some (P1752.pieceOf c x P m (J b) r).first

/-- Kind, cutoff and rank by which the child b is named (as in `P1302.childStep`). -/
def childName (b : S12.Address) : Option (Bool × ℚ × ℕ) :=
  b.getLast?.bind fun i => Encodable.decode (α := Bool × ℚ × ℕ) (if b.dropLast = [] then i - 1 else i)

/-- The positive cutoffs in the names of the callers. They are finitely many. -/
def cutoffs (c : FiniteChartCode) : Set ℚ := {κ | 0 < κ ∧ ∃ b ∈ P1302.callers c, ∃ f r, childName b = some (f, κ, r)}

/-- Jump of one side of a path. -/
def leap (w : S12.SidePath) (a : Fin 2) (t : ℝ≥0) : ℝ := w t a - Function.leftLim (fun r => w r a) t

/-- Scales whose sweeps have no jump exactly at a cutoff, and no large jump at their very end. The unit of the cutoffs is the
length of the central ring. -/
def Calm (c : FiniteChartCode) : Set ChartScales :=
  {s | lin c (centralForm c) s ≠ 0 ∧ (0 < lin c (centralForm c) s → ∀ i < c.key.schema.sweeps, ∀ κ ∈ cutoffs c, ∀ a : Fin 2,
    (∀ t : ℝ≥0, (t : ℝ) ≤ s.2.1 i → |leap (s.2.2 i) a t| ≠ κ * lin c (centralForm c) s) ∧
    ∀ t : ℝ≥0, (t : ℝ) = s.2.1 i → |leap (s.2.2 i) a t| < κ * lin c (centralForm c) s)}

/-- Two different requests for a bridge do not designate the same step. (Off the zero sets of finitely many forms.) -/
def Apart (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop :=
  ∀ i j a ε ε', (P1752.reqs c)[i]? = some (.bridge a ε) → (P1752.reqs c)[j]? = some (.bridge a ε') → i ≠ j →
    (P1752.pieceOf c x P m i (.bridge a ε)).first ≠ (P1752.pieceOf c x P m j (.bridge a ε')).first

/-- The matching of children and designated jumps is locally constant in the scales. -/
def Matching : Prop := OnScales fun c _ P =>
  ∃ (J : ChartScales → S12.Address → ℕ) (W : Finset (Fin c.firsts → ℝ)), (range J).Finite ∧ (∀ w ∈ W, w ≠ 0) ∧
    centralForm c ∈ W ∧
    ∀ s ∈ Calm c, (∀ w ∈ W, lin c w s ≠ 0) → (∀ᶠ s' in 𝓝 s, J s' = J s) ∧
      ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, KeyFine c (P j) k → keyScales c (P j) k ∈ V →
        ∀ m x, H22.Whole c (P j) m x → rawChartKey c x (P j) m = k → Apart c (P j) m x ∧ Cuts c (P j) m x (J s)

/-- Number of moves of a word beyond the size θ: upwards (faces) or downwards (bridges). -/
def bigMoves (w : List S08.RawMove) (up : Bool) (θ : ℝ) : ℕ :=
  (w.filter fun z => if up then decide (θ < (z.2 : ℝ)) else decide (θ < -(z.2 : ℝ))).length

/-- Kind of a request for a jump. -/
def isUp : MosaicRequest → Bool
  | .bridge _ _ => false
  | _ => true

/-- Number of steps in request number i (a sweep) which are large for the names with cutoff κ. -/
def sweepBig (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : ℕ) (κ : ℚ) (up : Bool) : ℕ :=
  match (P1752.reqs c)[i]? with
  | some r => ((mosaicJumpIndices x r.address (palmBlue x) κ up).filter fun l =>
      decide ((P1752.pieceOf c x P m i r).first ≤ l ∧ l < (P1752.pieceOf c x P m i r).last)).length
  | none => 0

/-- The designated jump number j is large for the names with cutoff κ. -/
def jumpBig (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (j : ℕ) (κ : ℚ) : Prop :=
  ∃ r, (P1752.reqs c)[j]? = some r ∧ r.isJump = true ∧ (P1752.pieceOf c x P m j r).first ∈ mosaicJumpIndices x r.address (palmBlue x) κ (isUp r)

/-- Perimeter of the caller a at the end of what the chart sees of it. -/
def lastPerim (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) : ℕ :=
  P1598.perim x a (min (P1302.stopStep c x P m a) (mosaicTrace x a).length)

/-- The form of the entry number i of `P1751.callerSizes`; f a is the birth of a. -/
def entry (c : FiniteChartCode) (f : S12.Address → S12.Address) (J : S12.Address → ℕ) (i : ℕ) : Fin c.firsts → ℝ :=
  match (P1302.callers c)[i / 3]? with
  | none => 0
  | some a => match i % 3 with
    | 0 => birthForm c J a
    | 1 => birthForm c J a + ledgerForm c a
    | _ => if P1302.readsTarget c a then birthForm c J (f a) else birthForm c J a

end CriticalFK.P1923
