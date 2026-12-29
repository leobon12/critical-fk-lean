import CriticalFK.F04PathDefinitions
import MoT.Pf.S22_C2

/-! # P32: Cauchy records and closed half-stable ranges

All almost-sure path conclusions are on the sample space. The closed-range
code uses rational compact intervals; it includes jump left endpoints but
never fills the intervals crossed by jumps. Independence in the application
is between independent paths, or between past and future at a fixed split.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32

abbrev PairPath := F04.CadlagPath
abbrev IsCauchyPairLaw := F04.IsCauchyPairLaw

/-- The two independent sides, in the normalization of page 52. -/
def coordinate (side : Bool) (w : PairPath) (t : ℝ≥0) : ℝ :=
  if side then (w.val t).2 else (w.val t).1

/-- A record at the current value; closing this set includes limiting records. -/
def recordTimes (x : ℝ≥0 → ℝ) : Set ℝ≥0 :=
  closure {t | ∀ u ≤ t, x t ≤ x u}

/-- Descending record depths. Only endpoints, never filled jump intervals. -/
def recordHeights (x : ℝ≥0 → ℝ) : Set ℝ :=
  closure ((fun t => -x t) '' {t | ∀ u ≤ t, x t ≤ x u})

/-- Changing sign exchanges ascending and descending records. -/
def oriented (up : Bool) (x : ℝ≥0 → ℝ) : ℝ≥0 → ℝ :=
  if up then fun t => -x t else x

/-- Countably many compact-interval tests for a closed set. -/
def closedSetCode (A : Set ℝ) : (ℚ × ℚ) → Bool :=
  fun q => decide ((A ∩ Icc (q.1 : ℝ) (q.2 : ℝ)).Nonempty)

/-- Equality in law with a closed half-stable range. This is an output property. -/
def HasHalfStableRangeLaw {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → Set ℝ) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
    (T : ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P' ∧
      MoT.Lev.IsStableSub (1 / 2) 1 T P' ∧
      IdentDistrib (fun ω => closedSetCode (R ω))
        (fun ω => closedSetCode (closure (range fun t => T t ω))) P P'

/-- Either of the two vertical endpoints over a real time. -/
def endpoint (pre : Bool) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if pre then Function.leftLim x t else x t

/-- The real-time part of a minimum linkage, with all four endpoint choices. -/
def MinimumLink (x : ℝ≥0 → ℝ) (s t : ℝ≥0) : Prop :=
  ∃ pre post : Bool, endpoint pre x s = endpoint post x t ∧
    ∀ u ∈ Ioo s t, endpoint pre x s ≤ x u

/-- A nontrivial one-sided record interval ending or beginning at `t`. -/
def HasRecordInterval (x : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop :=
  ∃ (s : ℝ≥0) (pre : Bool), s ≠ t ∧
    ∀ u ∈ uIoo s t, endpoint pre x t ≤ x u

end CriticalFK.P32
