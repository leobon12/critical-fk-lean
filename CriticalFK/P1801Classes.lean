import CriticalFK.P1801Defs
import CriticalFK.P1801Order
import CriticalFK.P1629Compiler
import CriticalFK.P1684Final

/-! P1801: the repaired form of `P1629.Gap5`, and the vocabulary for its proof. Every realization of a code is
compared with ONE good sample. The class of a slot of a created interface is its place among the ends of all interfaces (`Near`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1801
open I01 P866

section defs
variable (c : FiniteChartCode) (q : Row) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

/-- `P866.wit`, `P866.slot` with the repaired witness. -/
def wit : (ℕ × ℕ) × (ℕ × ℕ) :=
  (witness (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev q.branch).getD ((0,0),(0,0))
def slot : ℕ := (wit c q x P m).1.1
end defs

/-- Text of `P866.SameLift` with the repaired witness. -/
structure SameLift (c : FiniteChartCode) (q : Row) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks) : Prop where
  rim : ∀ a, a <+: q.address c → (slot c q x P m ∈ rim x a ↔ slot c q x' P' m' ∈ P866.rim x' a)
  lift : ∀ a, a <+: q.address c → slot c q x P m ∈ P866.rim x a → ¬ (AtBirth c q.consumer.1 a ∧ freshAt x a = some true) →
      (rimPos x a (slot c q x P m) < sourceAt x a ↔ rimPos x' a (slot c q x' P' m') < sourceAt x' a) ∧
      (slot c q x P m ∈ rightAt x a ↔ slot c q x' P' m' ∈ rightAt x' a)
  first : (wit c q x P m).1.2 = 0 ↔ (wit c q x' P' m').1.2 = 0
  head : (((chartInterface x P c.key.requests m q.consumer).head?.map Prod.fst = some (slot c q x P m)) ↔
    ((chartInterface x' P' c.key.requests m' q.consumer).head?.map Prod.fst = some (slot c q x' P' m')))

def Lifts (c : FiniteChartCode) : Prop :=
  ∀ q : Row, q.In c → ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → SameLift c q x P m x' P' m'

/-- The repaired `P1629.Gap5`. -/
def Gap5_repaired : Prop := OnStable fun c => P1629.Normal c → Steady c → Lifts c

/-! ### Classes -/

/-- A creating and a consuming port. -/
structure Ports (s t : BoundaryPort) : Prop where
  source : s.2.1 = true
  consumer : t.2.1 = false
  source_kind : s.2.2 = 0 ∨ s.2.2 = 1
  consumer_kind : t.2.2 = 0 ∨ t.2.2 = 1

section classes
variable (c : FiniteChartCode) (s t : BoundaryPort) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

/-- The common slots of two interfaces, each with its two positions. -/
abbrev Comm : List ((ℕ × ℕ) × (ℕ × ℕ)) := pairs (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t)

/-- Position in the source `s` of the first or last label of the interface `r`, if it lies there. -/
def endAt (r : BoundaryPort) (last : Bool) : Option ℕ :=
  (P965.endOf ((chartInterface x P c.key.requests m r).map Prod.fst) last).bind fun e =>
    ((chartInterface x P c.key.requests m s).find? fun u => u.1 = e).map Prod.snd
end classes

/-- Two positions in the source `s`, at two samples, have the same place among the ends of all interfaces. -/
def Near (c : FiniteChartCode) (s : BoundaryPort) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : ℕ) (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks) (a' : ℕ) : Prop :=
  ∀ r last, (endAt c s x P m r last).map (compare · a) = (endAt c s x' P' m' r last).map (compare · a')

/-- The address of the caller of a port. -/
def adr (c : FiniteChartCode) (t : BoundaryPort) : S12.Address := ((P866.reqs c)[t.1]?.map MosaicRequest.address).getD []

/-- The type of a slot which goes to the port `t`: the rims on which it lies, there before or after the source, and the side of the target. -/
def SameType (c : FiniteChartCode) (t : BoundaryPort) (x : PalmSample) (v : ℕ) (x' : PalmSample) (v' : ℕ) : Prop :=
  ∀ a, a <+: adr c t → (v ∈ rim x a ↔ v' ∈ rim x' a) ∧
    (v ∈ rim x a → ¬ (AtBirth c t.1 a ∧ freshAt x a = some true) →
      (rimPos x a v < sourceAt x a ↔ rimPos x' a v' < sourceAt x' a) ∧ (v ∈ rightAt x a ↔ v' ∈ rightAt x' a))

/-- **The class fixes the type.** -/
def Shadow (c : FiniteChartCode) : Prop :=
  ∀ s t, Ports s t → ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → ∀ y ∈ Comm c s t x P m, ∀ y' ∈ Comm c s t x' P' m',
    Near c s x P m y.1.2 x' P' m' y'.1.2 → (y.1.2 = 0 ↔ y'.1.2 = 0) ∧ (y.2.2 = 0 ↔ y'.2.2 = 0) ∧ SameType c t x y.1.1 x' y'.1.1

/-- Every label stands once in an interface, the positions of a source increase, and the first label of a consumer has the position 0. -/
def Plain (c : FiniteChartCode) : Prop :=
  ∀ s t, Ports s t → ∀ x P m, c.Realized x P m →
    (chartInterface x P c.key.requests m s).Pairwise (fun u v => u.2 < v.2) ∧
    ((chartInterface x P c.key.requests m s).map Prod.fst).Nodup ∧ ((chartInterface x P c.key.requests m t).map Prod.fst).Nodup ∧
    ∀ u, (chartInterface x P c.key.requests m t).head? = some u → u.2 = 0

/-- A common slot at a position 0 is an end of an interface, so it is there in every realization. -/
def Roles (c : FiniteChartCode) : Prop :=
  ∀ s t, Ports s t → ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → ∀ y ∈ Comm c s t x P m, (y.2.2 = 0 ∨ y.1.2 = 0) →
    ∃ y' ∈ Comm c s t x' P' m', Near c s x P m y.1.2 x' P' m' y'.1.2

/-- **The good sample has every class**: a class of common slots of ANY realization has common slots at this sample. -/
def Full (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ s t, Ports s t → ∀ x' P' m', c.Realized x' P' m' → ∀ y' ∈ Comm c s t x' P' m', ∃ y ∈ Comm c s t x P m, Near c s x P m y.1.2 x' P' m' y'.1.2

/-- **Equal values at the good sample are not accidental.** -/
def Honest (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ s t rev, Ports s t → (rev = P1684.nat s.2.2 t.2.2 ∨ ∀ y ∈ Comm c s t x P m, y.2.2 = 0) →
    (∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, Near c s x P m y.1.2 x P m w.1.2 → pairValue rev y = pairValue rev w) ∧
    ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, pairValue rev y = pairValue rev w →
      (∀ x' P' m', c.Realized x' P' m' → ∀ y' ∈ Comm c s t x' P' m', ∀ w' ∈ Comm c s t x' P' m',
        Near c s x P m y.1.2 x' P' m' y'.1.2 → Near c s x P m w.1.2 x' P' m' w'.1.2 → pairValue rev y' = pairValue rev w') ∧
      (∀ u ∈ Comm c s t x P m, y.1.2 ≤ u.1.2 → u.1.2 ≤ w.1.2 → pairValue rev u = pairValue rev y) ∧
      (y.2.2 ≠ 0 → w.2.2 ≠ 0 → y.1.2 ≠ 0 → w.1.2 ≠ 0 → SameType c t x y.1.1 x w.1.1)

/-- A property of a code and of the samples of its own sequence, from some size on. -/
def AtStable (Q : FiniteChartCode → PalmSample → ℝ → MosaicMarks → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c : FiniteChartCode, (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) →
      P1629.Normal c → Steady c → ∀ᶠ j in atTop, Q c (p.finite j ω) (p.scale j) m

end CriticalFK.P1801
