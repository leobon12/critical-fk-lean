import CriticalFK.I01DefsTreeCharts

/-! Quantifiers and small readers for the closed statements of Section 7.4.
"For every chart of every common block extraction" is one quantifier, used by
all statements with the suffix `_actual`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.I01

/-- For every common block extraction and every separable chart code. -/
def OnBlockCharts (S : ∀ {Ω : Type} [MeasurableSpace Ω], PrimaryData Ω → LocalReaders →
    BlockLimits Ω → FiniteChartCode → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω),
    IsBlockExtraction p F L → ∀ c : FiniteChartCode, c.Separable → S p F L c

/-- The same with the Borel maps of Lemma 7.15 and a bound for the marks. The maps
exist by `L7_15_readers`; the statements hold for every choice of them. -/
def OnCharts (S : ∀ {Ω : Type} [MeasurableSpace Ω], PrimaryData Ω → LocalReaders →
    BlockLimits Ω → ChartReaders → FiniteChartCode → ℕ → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω),
    IsBlockExtraction p F L → ∀ R : ChartReaders, IsChartReaders p L R →
      ∀ c : FiniteChartCode, c.Separable → ∀ bound : ℕ, S p F L R c bound

/-- All marked charts of type c, without a bound for the counting marks. -/
def allChartMeasure {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) : Measure (Ω × MosaicMarks) :=
  (p.law.prod mosaicMarkLaw).restrict (⋃ bound, stableChartEvent p c bound)

theorem ae_allCharts {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (q : Ω × MosaicMarks → Prop) :
    (∀ᵐ z ∂allChartMeasure p c, q z) ↔ ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound, q z :=
  ae_restrict_iUnion_iff _ _

/-- The fresh pieces of a caller. The survivor of its route is one of them. The
red central caller has address [0], so the children of the blue one are [k+1]. -/
def childAddress (a : S12.Address) (k : ℕ) : S12.Address :=
  if a = [] then [k+1] else a ++ [k]

def addressAt (n : ℕ) : S12.Address := (Encodable.decode (α := S12.Address) n).getD []

/-- The tape without the source and the target list of one birth key. -/
def eraseKey (k : List ℕ) (x : PalmSample) : PalmSample :=
  ⟨x.1,((x.2.1.1,fun q => if (q.1 = 1 ∨ q.1 = 2) ∧ q.2.1 = k then 0 else x.2.1.2 q),x.2.2)⟩

/-- Everything except the seeds of the birth key number k. -/
@[reducible] def tapeWithout (k : ℕ) : MeasurableSpace PalmSample :=
  MeasurableSpace.comap (eraseKey ((Encodable.decode (α := List ℕ) k).getD [])) inferInstance

/-- The birth key at an address; absent callers get a key which no disk has. -/
def birthKeyAt (n : ℕ) (x : PalmSample) : ℕ :=
  Encodable.encode (((finiteCaller x (addressAt n)).map (·.disk.key)).getD [2])

/-- A complete caller of positive perimeter starts at this address. A caller of
perimeter zero uses no seed. -/
def freshAt (n : ℕ) (x : PalmSample) : Prop :=
  ∃ c, finiteCaller x (addressAt n) = some c ∧ c.fresh = true ∧ 0 < c.disk.filling.1

/-- One physical birth, seen at two addresses. -/
def sameBirthAt (x : PalmSample) (i j : ℕ) : Prop :=
  ∃ c d, finiteCaller x (addressAt i) = some c ∧ finiteCaller x (addressAt j) = some d ∧
    c.disk.blue = d.disk.blue ∧ Set.range c.disk.dart = Set.range d.disk.dart ∧
    0 < c.disk.filling.1 ∧ 0 < d.disk.filling.1 ∧ c.disk.cell = d.disk.cell

def conflictingAt (x : PalmSample) (i j : ℕ) : Prop :=
  freshAt i x ∧ freshAt j x ∧ ∃ c d, finiteCaller x (addressAt i) = some c ∧
    finiteCaller x (addressAt j) = some d ∧
    (c.disk.blue ≠ d.disk.blue ∨ c.disk.cell ≠ d.disk.cell)

/-- Route and duration of the first caller of a continuation. -/
def rootPath (T : S12.PrimaryInput) : S12.SidePath :=
  match T [] with
  | .inl _ => stepWordPath 0 []
  | .inr v => v.2.2.2.2.2.2.1

def rootDuration (T : S12.PrimaryInput) : ℝ≥0∞ :=
  match T [] with
  | .inl _ => 0
  | .inr v => v.2.2.2.2.1

/-- Two routes in one disk have the same prefix up to time t. The side lengths count
from the source to the TARGET, so they start at different values for two targets (the
known change of coordinates, p. 122); the increments are compared. -/
def PrefixAgree (T T' : S12.PrimaryInput) (t : ℝ≥0) : Prop :=
  ∀ s ≤ t, rootPath T s - rootPath T 0 = rootPath T' s - rootPath T' 0

/-- The hypothetical continuation number q in the attached disk i. Query 0 is the
fresh caller, query j+1 the caller with entry `diskEntryQuery j`. -/
def payloadTree (u : BlockPayload) (i q : ℕ) : S12.PrimaryInput := u.2 (Nat.pair i q)

/-- A test of Lemma 7.15: disk i, query q, time t. -/
abbrev PrefixTest := ℕ × ℕ × ℚ

def prefixTest (n : ℕ) : PrefixTest := (Encodable.decode (α := PrefixTest) n).getD (0,0,0)

def PrefixTest.time (t : PrefixTest) : ℝ≥0 := Real.toNNReal (t.2.2 : ℝ)

/-- The limiting route of the query shares MORE than the tested prefix with the
actual continuation, and both go on. Order and positions are strict. -/
def strictPrefix {Ω : Type} (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks)
    (z : Ω × MosaicMarks) (n : ℕ) : Prop :=
  let t := prefixTest n
  let T := payloadTree (L.actual c b z).2 t.1 t.2.1
  let T' := (L.cut c z).2.2 (some b) t.1
  ∃ s > t.time, PrefixAgree T T' s ∧ (s : ℝ≥0∞) < rootDuration T ∧ (s : ℝ≥0∞) < rootDuration T'

/-- The query has the source of the entry: query zero for a fresh entry, a query with source zero for an entry which
keeps its active slot. It is read from the entry mode. Nothing is said on two explorations of one map from different
sources (pp. 74, 122). -/
def compatibleTest {Ω : Type} (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks)
    (z : Ω × MosaicMarks) (n : ℕ) : Prop :=
  let t := prefixTest n
  let mode := (L.cut c z).2.1 (some b) t.1
  (mode.1 = true ∧ t.2.1 = 0) ∨
    (mode.1 = false ∧ ∃ q, t.2.1 = q + 1 ∧ (diskEntryQuery q).1 = 0)

/-- The finite decision: the two peelings make the same steps up to this time. -/
def finitePrefix {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (b : Fin c.blocks) (j n : ℕ) (z : Ω × MosaicMarks) : Bool :=
  let t := prefixTest n
  decide (PrefixAgree
    (payloadTree (actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)).2 t.1 t.2.1)
    ((finiteChartCut c (p.finite j z.1) (p.scale j) z.2).2.2 (some b) t.1) t.time)

/-- The library of all charts of one extraction: separable codes and mark bounds. -/
abbrev ChartIndex := {c : FiniteChartCode // c.Separable} × ℕ

def chartLibrary {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω)
    (R : ChartReaders) (k : ChartIndex) := chartExperiment p L R k.1.val k.2

def chartLocalType (k : ChartIndex) (b : Fin k.1.val.blocks) : LocalChartType := ⟨k.1.val,b⟩

theorem childAddress_root (k : ℕ) : childAddress [] k = [k+1] := rfl
theorem childAddress_child (i k : ℕ) (a : S12.Address) :
    childAddress (i :: a) k = i :: (a ++ [k]) := by simp [childAddress]

end CriticalFK.I01
