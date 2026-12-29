import CriticalFK.I01DefsBlockAtoms

/-! Independent finite semantics for the raw minimum test. In particular the
minimum is computed from every operation of the actual sweep, and is not a
copy of an interface translation row. Heights are ordinary-list heights,
counted from the target, as in S08. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

def sweepIncrement (s : F14.Side) (a : F14.Step) : ℤ :=
  let z := S08.forgetStep a
  if z.1 = s then z.2 else 0

/-- Including the empty prefix fixes the convention at the initial top. -/
def sweepPrefixHeights (s : F14.Side) (w : List F14.Step) : List ℤ :=
  (List.range (w.length + 1)).map fun j => ((w.take j).map (sweepIncrement s)).sum

/-- A total minimum with zero included. This agrees with the minimum of the
nonempty prefix list above, also when the sweep has no operations. -/
def sweepRawMinimum (s : F14.Side) (w : List F14.Step) : ℤ :=
  (sweepPrefixHeights s w).foldr min 0

def MosaicPiece.rawMinimum {x : PalmSample} (p : MosaicPiece x) (s : F14.Side) : ℤ :=
  sweepRawMinimum s (p.events.map (·.step))

def MosaicPiece.initialTop {x : PalmSample} (p : MosaicPiece x) (s : F14.Side) : ℤ :=
  ((p.before.map (fun z => (z.frame.sideList s).length)).getD 0 : ℕ)

/-- The actual occurrence is tested at every state. An occurrence which leaves
the ordinary list and is later an active slot is not declared persistent. -/
def MosaicPiece.persistentOrdinary {x : PalmSample} (p : MosaicPiece x)
    (s : F14.Side) (v : ℕ) : Prop :=
  (∃ z, p.before = some z ∧ v ∈ z.frame.sideList s) ∧
    ∀ e ∈ p.events, v ∈ e.after.frame.sideList s

/-- Direct comparison with all raw prefix heights, before taking a minimum.
The preceding tests have their own supplied Boolean results; the strict bit
is kept separate from the numerical anchor. This is a finite interpreter,
not an assertion of physical realization for arbitrary integer inputs. -/
def rawPrefixPasses (strict : Bool) (u : ℤ) (s : F14.Side)
    (w : List F14.Step) : Prop :=
  (if strict then u < 0 else u ≤ 0) ∧
  ∀ t ∈ sweepPrefixHeights s w, if strict then u < t else u ≤ t

def rawSweepComparison {d r : ℕ} (anchor : S12.IntegerRow d r)
    (strict : Bool) (s : F14.Side) (w : List F14.Step)
    (preceding : ℤ → F07.IntVec d → F07.IntVec r → Prop) :
    S12.SweepComparison d r where
  translation := anchor
  strict := strict
  rawMinimum := sweepRawMinimum s w
  preceding := preceding
  reaches u Y e := preceding u Y e ∧ rawPrefixPasses strict (u + anchor.eval Y e) s w

theorem le_foldr_min (u z : ℤ) (l : List ℤ) :
    u ≤ l.foldr min z ↔ u ≤ z ∧ ∀ t ∈ l, u ≤ t := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons,
      forall_eq_or_imp]; tauto

theorem lt_foldr_min (u z : ℤ) (l : List ℤ) :
    u < l.foldr min z ↔ u < z ∧ ∀ t ∈ l, u < t := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, lt_min_iff, ih, List.mem_cons,
      forall_eq_or_imp]; tauto

theorem rawPrefixPasses_iff (strict : Bool) (u : ℤ) (s : F14.Side)
    (w : List F14.Step) :
    rawPrefixPasses strict u s w ↔
      if strict then u < sweepRawMinimum s w else u ≤ sweepRawMinimum s w := by
  cases strict <;> simp [rawPrefixPasses, sweepRawMinimum, le_foldr_min, lt_foldr_min]

end CriticalFK.I01
