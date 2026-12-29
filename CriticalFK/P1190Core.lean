import CriticalFK.P564Plan
import CriticalFK.P659SideSeeds

/-! P1190: finite interfaces for transporting one nuisance continuation. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1190
open I01 P564

/-- Every finite slot occurs in each countable target supply. This is a countable
intersection of probability-one events, including the spare sixth supply. -/
def Visits (u : Seeds) : Prop :=
  ∀ (e : Fin 6) (key : List ℕ) (p : ℕ) (i : Fin p),
    ∃ j, cyclicSlot p (u (e, key, j)) = some i

/-- The geometric and entry-form invariants, without a claim about the future tree.
The positive-perimeter qualification in the last clause leaves point callers legal. -/
structure EntryGeometry {k : ℕ} (x : FiniteSample k)
    (d : FanCaller (ST1.representative x.1.1)) : Prop where
  located : P659.Located d.disk
  injective : Function.Injective d.disk.dart
  fresh : d.fresh = true → d = freshCaller x d.disk d.positive
  inherited : d.fresh = false → d.sourceIndex = 0 ∧ d.positive = false ∧
    (0 < d.disk.filling.1 → d.originalRim ≠ [])

/-- Old targets inside the disk are still boundary occurrences, and none of those
boundary targets has already been removed from the eligible pool. Only membership
matters here; the order of the inherited list is retained by `targetAt`. -/
def InheritedClear {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) : Prop :=
  (∀ t, t ∈ d.eligible ↔ t ∈ d.originalRim ∧ t ∈ d.disk.boundary) ∧
  ∀ t ∈ d.originalRim,
    t ∈ Set.range (fun a => sideNumber (d.disk.dart a)) → t ∈ d.disk.boundary

/-- A terminal may overwrite the two sign bits of an inherited mode. For fresh
entries those bits must agree with the actual birth; labels are the actual labels. -/
def ModeFits {k : ℕ} (x : FiniteSample k)
    (d : FanCaller (ST1.representative x.1.1)) (m : EntryMode) : Prop :=
  m.1 = d.fresh ∧ m.2.2 = (callerMode x d).2.2 ∧
    (d.fresh = true → m.2.1 = (d.positive, callerDirection x d))

/-- A fixed irrelevant tape when no cap exists. `entryTree` then ignores it. -/
def localTape {k : ℕ} (x : FiniteSample k)
    (d : FanCaller (ST1.representative x.1.1)) : Seeds :=
  match joinedDisk d.disk.filling.2 with
  | none => fun _ => 0
  | some J => localizedDiskSeeds x d.disk J

section Actual
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)

/-- The only non-null exceptional conditions left to the limiting argument.
Absence is always safe, including indices outside the finite request list. -/
def SafeEntry (j : ℕ) (z : Ω × MosaicMarks) (i : ℕ) : Prop :=
  ∀ d, entryAt p c j z i = some d →
    0 < d.disk.filling.1 ∧ (d.fresh = false → InheritedClear d)

/-- The finite almost-sure interface. It contains no comparison of trees and no
asymptotic assertion, and is preserved under conditioning on any raw key. -/
def EntryFacts (j : ℕ) (z : Ω × MosaicMarks) (i : ℕ) : Prop :=
  Visits (p.finite j z.1).2.1.2 ∧
    ∀ d, entryAt p c j z i = some d →
      EntryGeometry (p.finite j z.1).2.1 d ∧
        ModeFits (p.finite j z.1).2.1 d ((headerAt p c j z).1.2 i)

theorem finiteRest_tree (j : ℕ) (z : Ω × MosaicMarks) (i : ℕ) :
    (finiteRest p c j z).2.2 i =
      ((entryAt p c j z i).map (fun d =>
        callerTree (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)))).getD
          S12.emptyPrimary := rfl

theorem absent_agrees (j : ℕ) (z : Ω × MosaicMarks) (i : ℕ)
    (h : entryAt p c j z i = none) :
    (finiteRest p c j z).2.2 i =
      canonicalTree (p.scale j) i (tapeOfEntry p c j z i, headerAt p c j z) := by
  rw [finiteRest_tree, h]
  simp [canonicalTree, headerAt, h]

theorem present_canonical (j : ℕ) (z : Ω × MosaicMarks) (i : ℕ)
    (d : FanCaller (ST1.representative (p.finite j z.1).2.1.1.1))
    (h : entryAt p c j z i = some d) :
    canonicalTree (p.scale j) i (tapeOfEntry p c j z i, headerAt p c j z) =
      entryTree (p.scale j) d.disk.filling (localTape (p.finite j z.1).2.1 d)
        ((headerAt p c j z).1.2 i) := by
  simp only [canonicalTree, headerAt, h, Option.map_some, Option.some_ne_none, ite_false]
  unfold tapeOfEntry
  rw [h]
  unfold localTape
  cases hJ : joinedDisk d.disk.filling.2 with
  | none => simp [entryTree, hJ]
  | some J => simp [hJ]

theorem entryFacts_cond {bound j : ℕ} {i : ℕ}
    (h : ∀ᵐ z ∂finiteChartMeasure p c bound j, EntryFacts p c j z i)
    (key : RawChartKey c) :
    ∀ᵐ z ∂givenKey p c bound j key, EntryFacts p c j z i :=
  cond_absolutelyContinuous.ae_le h

end Actual

#print axioms absent_agrees
#print axioms present_canonical
#print axioms entryFacts_cond
end CriticalFK.P1190
