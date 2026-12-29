import CriticalFK.S20DefsTests
import CriticalFK.ST1Geometry
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Finite occurrence certificates and the interface for owner-supplied actual
record readers. These structures contain data only. In particular no closure,
minorization, null-transfer, independence or passage theorem is a field. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.S20

structure SeparatorCertificate where
  edges : List (ℕ × ℕ)
  vertices : List (List ℕ)
  pairings : List (ℕ × ℕ)
  pathOrder : List ℕ
  rootSectors : Option (ℕ × ℕ)
  beforeSides : List Bool
  afterSides : List Bool
  deriving Countable, DecidableEq

def sideSwitches : List Bool → ℕ
  | [] | [_] => 0
  | a :: b :: xs => (if a = b then 0 else 1) + sideSwitches (b :: xs)

def SeparatorCertificate.Odd (C : SeparatorCertificate) : Prop :=
  _root_.Odd (sideSwitches C.beforeSides) ∧ _root_.Odd (sideSwitches C.afterSides)
def SeparatorCertificate.cost (C : SeparatorCertificate) : ℝ := C.edges.length
def SeparatorCertificate.support (C : SeparatorCertificate) : Finset ℕ :=
  (C.vertices.flatten ++ C.pathOrder ++ C.pairings.flatMap (fun p => [p.1, p.2])).toFinset

/-- A complete cyclic rotation, not just consecutive edges along the path. -/
def ClosedCycle {n : ℕ+} (σ : ST1.Rotation n) (e : ℕ → ST1.Dart n) (v : List ℕ) : Prop :=
  v ≠ [] ∧ v.Nodup ∧ ∀ i : Fin v.length,
    σ (e v[i]) = e (v[(i.val + 1) % v.length]'(Nat.mod_lt _ (by have := i.isLt; omega)))

def IncidenceEmbedding {n : ℕ+} (σ : ST1.Rotation n)
    (C : SeparatorCertificate) (e : ℕ → ST1.Dart n) : Prop :=
  Set.InjOn e C.support ∧
  (∀ v ∈ C.vertices, ClosedCycle σ e v) ∧
  (∀ p ∈ C.pairings, ST1.edgeFlip n (e p.1) = e p.2) ∧
  (∀ p ∈ C.edges, ST1.edgeFlip n (e p.1) = e p.2) ∧
  (∀ v ∈ C.vertices, ∀ v' ∈ C.vertices, v ≠ v' →
    ∀ a ∈ v, ∀ b ∈ v',
      (ST1.vertexGraph σ).connectedComponentMk (e a) ≠
        (ST1.vertexGraph σ).connectedComponentMk (e b))

/-- Exactly which finite raw record encodes a certificate is a finite reading
relation. Unknown central operations are NOT among its retained pairings. -/
def EncodedBy (R : BufferedRecord DiskPayload) (C : SeparatorCertificate) : Prop :=
  let moves := R.before.moves ++ R.after.moves ++
    (R.helper.map RawBlock.moves).getD []
  (∀ p ∈ C.pairings,
    (∃ m ∈ moves, p ∈ m.pairings) ∨
    ∃ a b, R.seam = some (a, b) ∧ (p ∈ a.pairing ∨ p ∈ b.pairing)) ∧
  ∀ x ∈ C.support,
    (∃ m ∈ moves, x ∈ m.slots) ∨
    (∃ xs ∈ R.directIntervals, x ∈ xs) ∨
    ∃ a b, R.seam = some (a, b) ∧
      (x ∈ a.outerSlots ∨ x ∈ a.innerSlots ∨ x ∈ b.outerSlots ∨ x ∈ b.innerSlots)

/-- Model data supplied by S08/S19 for the actual finite realizations. `M`
is their existing countable completion space, not a second map definition.
Statement families below fix this reader rather than quantify over arbitrary
readers and falsely assert that every reader is the FK exploration. -/
structure PassageModel (M : Type*) [MeasurableSpace M] [Countable M] where
  realizes : M → Prop
  disk : M → DiskPayload
  read : ℕ → M → BufferedRecord DiskPayload
  omitted : ℕ → M → BufferData
  geometry : M → S19.SegmentGeometry ST1.Sphere ℕ
  map : (m : M) → Σ n : ℕ+, ST1.PlanarMap n
  certificateIndex : SeparatorCertificate → ℕ → M → ℕ
  sideTrace : SeparatorCertificate → ℕ → M → Bool → List Bool
  omittedVisits : SeparatorCertificate → ℕ → M → Finset ℕ
  ordinary : ℕ → Measure M
  reference : ℕ → Measure (BufferedRecord DiskPayload)
  lifted : ℕ → Measure (BufferedRecord DiskPayload)
  regular : ℕ → Set (BufferedRecord DiskPayload)
  regime : RecordRegime
  timeUnit : ℕ → ℝ
  perimeterUnit : ℕ → ℝ
  costUnit : ℝ → ℝ
  parameters : ℕ → LargeParameters
  scales : ScaleParameters
  goodBuffers : S19.Buffers

def PassageModel.completions {M : Type*} [MeasurableSpace M] [Countable M]
    (E : PassageModel M) (n : ℕ) (R : BufferedRecord DiskPayload) : Set M :=
  S20.completions E.realizes (E.read n) (E.omitted n) E.regime
    (E.timeUnit n) (E.perimeterUnit n) R

def PassageModel.buffered {M : Type*} [MeasurableSpace M] [Countable M]
    (E : PassageModel M) (n : ℕ) : Set M :=
  {m | E.realizes m ∧ Buffered E.regime (E.timeUnit n) (E.perimeterUnit n)
    (E.omitted n m) (E.read n m).helper.isSome
      (decide ((E.read n m).tags.transfer ≠ .none)) true}

def CertificateIn {M : Type*} [MeasurableSpace M] [Countable M]
    (E : PassageModel M) (C : SeparatorCertificate) (n : ℕ) (m : M) : Prop :=
  (∃ e : ℕ → ST1.Dart (E.map m).1, IncidenceEmbedding (E.map m).2.val C e) ∧
  let w := (E.geometry m).candidates (E.certificateIndex C n m)
  S19.ValidSeparator (E.geometry m) w ∧ S19.separatorCost w = C.cost

/-- The witness is chosen BEFORE the universal completion quantifier. -/
def UniversalCertificate {M : Type*} [MeasurableSpace M] [Countable M]
    (E : PassageModel M) (n : ℕ) (R : BufferedRecord DiskPayload) (budget : ℝ) : Prop :=
  ∃ C : SeparatorCertificate, EncodedBy R C ∧ C.Odd ∧ C.cost ≤ budget ∧
    ∀ m ∈ E.completions n R, CertificateIn E C n m ∧
      S19.GoodWitness (E.geometry m) E.scales.exponents E.goodBuffers
        (E.costUnit (E.parameters n).pStar) (E.parameters n).T
        (E.parameters n).k (E.parameters n).N (E.omitted n m).center
        (E.certificateIndex C n m)

def witnessFailure {M : Type*} [MeasurableSpace M] [Countable M]
    (E : PassageModel M) (n : ℕ) (budget : ℝ) : Set (BufferedRecord DiskPayload) :=
  {R | (E.completions n R).Nonempty ∧ ¬ UniversalCertificate E n R budget}

/-- The near and far sets include closures of every born disk and the
accumulation points of their unions. Root bands are removed BEFORE closure. -/
structure NearFarPieces (X : Type*) where
  mainGap : Set X
  gapOffspring : Set X
  innerFrontierBands : Set X
  seamNearBand : Set X
  helperGap : Set X
  helperInnerBands : Set X
  mainOuter : Set X
  outerOffspringExceptJ : Set X
  retainedPinch : Set X
  seamOutsideOpenBand : Set X
  helperTail : Set X
  helperTailOffspring : Set X
  exteriorWithRetainedRim : Set X

def nearSet {X : Type*} [TopologicalSpace X] (p : NearFarPieces X) : Set X :=
  closure (p.mainGap ∪ p.gapOffspring ∪ p.innerFrontierBands ∪
    p.seamNearBand ∪ p.helperGap ∪ p.helperInnerBands)
def farSet {X : Type*} [TopologicalSpace X] (p : NearFarPieces X) : Set X :=
  closure (p.mainOuter ∪ p.outerOffspringExceptJ ∪ p.retainedPinch ∪
    p.seamOutsideOpenBand ∪ p.helperTail ∪ p.helperTailOffspring ∪ p.exteriorWithRetainedRim)

example : sideSwitches [false, true, false] = 2 := rfl
example : sideSwitches [] = 0 := rfl
example (E : PassageModel Unit) (n : ℕ) (R : BufferedRecord DiskPayload) (K : ℝ)
    (h : UniversalCertificate E n R K) :
    ∃ C, ∀ m ∈ E.completions n R, CertificateIn E C n m := by
  obtain ⟨C, _, _, _, h⟩ := h
  exact ⟨C, fun m hm => (h m hm).1⟩

/-- Local homeomorphic lifts exclude every extra preimage over the inset.
This is stronger than bare global degree one, as required on p.196. -/
def UniqueInsetLifts (f : C(ST1.Sphere, ST1.Sphere)) (K : Set ST1.Sphere) : Prop :=
  ∃ U V : Set ST1.Sphere, IsOpen U ∧ IsOpen V ∧ K ⊆ V ∧
    ∃ h : U ≃ₜ V, (∀ x : U, f x = (h x).val) ∧ f ⁻¹' V ⊆ U

end CriticalFK.S20
