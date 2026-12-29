import CriticalFK.S10DefsDouble

/-! The single-density change of domain, pp. 90–91. Geometry is raw data;
absolute continuity, density bounds and level-line identification are NOT
assumptions in `ValidChange`. All conditional kernels are total selectors
whose exact disintegration identities are separately asserted. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def Disintegrates {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (R : X → Y) (F : X → Z)
    (K : Kernel Y Z) : Prop :=
  μ.map (fun x => (R x, F x)) = (μ.map R).compProd K

def selectedConditional {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (R : X → Y) (F : X → Z) : Kernel Y Z :=
  Classical.epsilon (Disintegrates μ R F)

structure ProtectedChange where
  side : Side
  targetDomain : Window
  chart : SphereMap
  target : Sph
  word : Word
  buffer : Fin 5 → Window

instance : MeasurableSpace ProtectedChange := MeasurableSpace.comap
  (fun d : ProtectedChange => (d.side, d.targetDomain, d.chart, d.target, d.word, d.buffer))
  inferInstance

def oldDomain (r : PairRecord) (d : ProtectedChange) : Window :=
  pairDomain (r.1, r.2.1) d.side

def innerCollar (r : PairRecord) (d : ProtectedChange) : Window :=
  win (points (oldDomain r d) ∩ (points (d.buffer 2) \ closure (points (d.buffer 1))))

def outerCollar (r : PairRecord) (d : ProtectedChange) : Window :=
  win (points (oldDomain r d) ∩ (points (d.buffer 4) \ closure (points (d.buffer 3))))

def comparisonWindow (r : PairRecord) (d : ProtectedChange) : Window :=
  (oldDomain r d ⊓ d.buffer 0) ⊔ innerCollar r d ⊔ outerCollar r d

def changedMean (r : PairRecord) (d : ProtectedChange) (z : ℂ) : ℝ :=
  d.word.mean 4 (localCoord (InverseOn d.chart half) z) + r.2.2

/-- The last clause is the room between the outer collar and the artificial boundary:
the two domains agree on a window A around the CLOSURE of buffer 4 (p. 90: the collars
lie between the protected range and the artificial changes). Agreement on the open
buffer alone allowed an artificial boundary on its frontier; a field with zero trace
there is singular to the old one on the outer collar. -/
def ValidChange (r : PairRecord) (d : ProtectedChange) : Prop :=
  ValidPair r d.side ∧
  ChordChart d.chart (onSphere d.targetDomain) r.2.1.arc.finish d.target ∧
  d.word.ready ∧
  (∀ i : Fin 5, IsCompact (closure (points (d.buffer i)))) ∧
  (∀ i : Fin 4, closure (points (d.buffer i.castSucc)) ⊆ points (d.buffer i.succ)) ∧
  d.target ∉ closure (onSphere (d.buffer 4)) ∧
  points d.targetDomain ∩ points (d.buffer 4) =
    points (oldDomain r d) ∩ points (d.buffer 4) ∧
  (∀ z ∈ frontier (points (oldDomain r d)) ∩ points (d.buffer 4),
    pt z ≠ r.2.1.arc.start → pt z ≠ r.2.1.arc.finish →
    Tendsto (fun w => pairHarmonic r d.side w - changedMean r d w)
      (𝓝[points (oldDomain r d)] z) (𝓝 0)) ∧
  (∀ x ∈ d.word.marks, d.chart (realPt x) ∈ onSphere (d.buffer 4) →
    d.chart (realPt x) = r.2.1.arc.start ∨ d.chart (realPt x) = r.2.1.arc.finish) ∧
  ∃ A : Window, IsCompact (closure (points A)) ∧
    closure (points (d.buffer 4)) ⊆ points A ∧
    d.target ∉ closure (onSphere A) ∧
    points d.targetDomain ∩ points A = points (oldDomain r d) ∩ points A ∧
    (∀ z ∈ frontier (points (oldDomain r d)) ∩ points A,
      pt z ≠ r.2.1.arc.start → pt z ≠ r.2.1.arc.finish →
      Tendsto (fun w => pairHarmonic r d.side w - changedMean r d w)
        (𝓝[points (oldDomain r d)] z) (𝓝 0)) ∧
    ∀ x ∈ d.word.marks, d.chart (realPt x) ∈ onSphere A →
      d.chart (realPt x) = r.2.1.arc.start ∨ d.chart (realPt x) = r.2.1.arc.finish

def oldBase (r : PairRecord) (d : ProtectedChange) : Measure (Fld (comparisonWindow r d)) :=
  (gffLaw (oldDomain r d) (pairHarmonic r d.side)).map
    (restrictField (comparisonWindow r d))

def targetRead (r : PairRecord) (d : ProtectedChange) (V : Window)
    (h : HField) : Fld V :=
  pullAdd V (localCoord (InverseOn d.chart half)) (fun _ => r.2.2) h

def newBase (r : PairRecord) (d : ProtectedChange) : Measure (Fld (comparisonWindow r d)) :=
  (d.word.field 4).map (targetRead r d (comparisonWindow r d))

def SafeCut (r : PairRecord) (d : ProtectedChange) (S : PrefixStop) (a : Curve) : Prop :=
  a ∈ S.hits ∧ (S.cut a).trace ⊆ onSphere (d.buffer 0) ∧
    (S.cut a).openTrace ⊆ onSphere (oldDomain r d) ∧
    (S.cut a).finish ∈ onSphere (oldDomain r d)

def oldStopped (Q : Measure DoubleSample) (r : PairRecord) (d : ProtectedChange)
    (S : PrefixStop) : Measure (Curve × Fld (comparisonWindow r d)) :=
  (Q.restrict {x | SafeCut r d S x.arm}).map
    (fun x => (S.cut x.arm, restrictField (comparisonWindow r d) x.lift))

def newStopped (r : PairRecord) (d : ProtectedChange) (S : PrefixStop) :
    Measure (Curve × Fld (comparisonWindow r d)) :=
  ((paired 4 d.word).restrict {x | SafeCut r d S (x.1.map d.chart)}).map
    (fun x => (S.cut (x.1.map d.chart), targetRead r d (comparisonWindow r d) x.2))

def insertedKernel {V : Window} (P : Measure (Curve × Fld V)) : Kernel Curve (Fld V) :=
  selectedConditional P Prod.fst Prod.snd

def SingleTilt (Q : Measure DoubleSample) (r : PairRecord) (d : ProtectedChange)
    (R : Fld (outerCollar r d) → ℝ≥0∞) : Prop :=
  Measurable R ∧
  (∀ᵐ h ∂oldBase r d,
    0 < R (restrictField (outerCollar r d) h) ∧ R (restrictField (outerCollar r d) h) < ∞) ∧
  newBase r d = (oldBase r d).withDensity (fun h => R (restrictField (outerCollar r d) h)) ∧
  ∀ S : PrefixStop, S.Valid →
    let P := oldStopped Q r d S
    let T := newStopped r d S
    Disintegrates P Prod.fst Prod.snd (insertedKernel P) ∧
    Disintegrates T Prod.fst Prod.snd (insertedKernel T) ∧
    oldStopped (Q.withDensity (fun x => R (restrictField (outerCollar r d) x.lift))) r d S = T ∧
    ∀ᵐ a ∂P.map Prod.fst, ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      (insertedKernel T a).rnDeriv (insertedKernel P a) =ᵐ[insertedKernel P a]
        (fun h => c * R (restrictField (outerCollar r d) h))

example {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (R : X → Y) (F : X → Z) :
    (∃ K, Disintegrates μ R F K) → Disintegrates μ R F (selectedConditional μ R F) :=
  Classical.epsilon_spec

end CriticalFK.S10
