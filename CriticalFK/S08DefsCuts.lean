import CriticalFK.S08DefsPalm
import CriticalFK.S04DefsMarks
import CriticalFK.S07DefsBranch
import CriticalFK.S03DefsUnits

/-! Actual cut records. The existence of these records, their measurability,
and their laws are conclusions. Interior covariance alone is not called a
welding theorem. Closure maps and simultaneous seam matching are separate. -/
noncomputable section
open MeasureTheory Set Filter IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

abbrev SphereClosureMap := C(S07.ClosedDisk, ST3.Sphere)
abbrev QuantumPair := MatchedPair S04.DiskState

def diskArea (d : S04.DiskState) : ℝ := (d.2.1 : Measure ℂ).real univ

/-- One JOINTLY measurable family of area kernels for all perimeters. A separate
choice for each perimeter would leave `matchedPairLaw`, a bind over (s,v), without
the measurability it needs. -/
def IsDiskAreaKernel (γ : ℝ) (K : ℝ → ℝ → Measure S04.DiskState) : Prop :=
  Measurable (Function.uncurry K) ∧ ∀ s : ℝ, 0 < s →
    IsAreaDisintegration (S04.diskLaw γ s) diskArea
      (S04.diskAreaLaw (S04.shape γ) s) (K s)

def diskAreaKernel (γ : ℝ) : ℝ → ℝ → Measure S04.DiskState :=
  if h : ∃ K, IsDiskAreaKernel γ K then h.choose else fun _ _ => 0

def quantumPairLaw (γ C : ℝ) : Measure QuantumPair :=
  matchedPairLaw (S04.shape γ) C (diskAreaKernel γ)

def separatedQuantumPairLaw (γ C : ℝ) : Measure QuantumPair :=
  separatedPairLaw (S04.shape γ) C (diskAreaKernel γ)

def closureExtension (e : SphereClosureMap) (z : ℂ) : ST3.Sphere :=
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then e ⟨z, h⟩ else OnePoint.infty

/-- The change of field is computed in a Mobius chart whose pole is outside
the chosen component. This handles both sphere sides without a fake planar
chart through infinity. Areas are the ACTUAL restricted sphere measure. -/
def InteriorCut (γ : ℝ) (x : PalmPoint) (side : Bool)
    (d : S04.DiskState) (e : SphereClosureMap) : Prop :=
  ∃ (M : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius M ∧
    DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ Set.InjOn φ (Metric.ball 0 1) ∧
    (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 = sideDomain x.2.1 side ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      closureExtension e z = M (OnePoint.some (φ z))) ∧
    d.1 = MoT.chg γ quantumStrip (fun z => φ (S04.compactify z))
      (ST2.localField (ST2.QGamma γ) (ST2.recoordinate (ST2.QGamma γ) x.1.1 M)) ∧
    d = S04.diskState γ d.1 ∧
    (d.2.1 : Measure ℂ).map (closureExtension e) =
      (x.1.2 : Measure ST3.Sphere).restrict (sideDomain x.2.1 side)

/-- Quantum relative phase is in [0,1). It reverses boundary orientation.
The same pair of closure maps is used for every label, not merely a.e. labels. -/
def ActualPair (γ : ℝ) (x : PalmPoint) (p : QuantumPair)
    (e : Bool → SphereClosureMap) : Prop :=
  0 < p.1.1 ∧ 0 < p.1.2 ∧ p.1.2 < 1 ∧ p.2.2 ∈ Ico 0 1 ∧
  p.1.2 = sideArea x ∧
  InteriorCut γ x x.2.2 p.2.1.1 (e false) ∧
  InteriorCut γ x (!x.2.2) p.2.1.2 (e true) ∧
  Function.Injective (e false) ∧ Function.Injective (e true) ∧
  S04.CircleLength p.2.1.1.2.2 p.1.1 ∧ S04.CircleLength p.2.1.2.2.2 p.1.1 ∧
  (∀ t : ℝ,
    closureExtension (e false) (S04.boundaryLabel p.2.1.1.2.2 (-1) t) =
    closureExtension (e true) (S04.boundaryLabel p.2.1.2.2.2 (-1) (p.2.2 - t)))

abbrev DecoratedPalmPoint := ST2.State × ST3.LoopCollection × ST3.Loop × Bool

def forgetPalm (x : DecoratedPalmPoint) : PalmPoint := (x.1, x.2.2)

def decoratedLoopPalm (P : Measure ST2.State) (ν : Measure ST3.LoopCollection) :
    Measure DecoratedPalmPoint :=
  (P.prod ν).bind (fun x => ((loopCounting x.2).prod fairSide).map
    (fun y => (x.1, x.2, y.1, y.2)))

def criticalDecoratedPalm : Measure DecoratedPalmPoint :=
  decoratedLoopPalm (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure ST3.LoopCollection)

/-- The interior collections really are the original sphere loops, retaining
nesting and multiplicity, pulled through the SAME charts as the disk fields. -/
def InteriorDecoration (Γ Δ : ST3.LoopCollection) (U : Set ST3.Sphere)
    (e : SphereClosureMap) : Prop :=
  ∃ b : ST3.Occurrence Δ ≃ {i : ST3.Occurrence Γ | (ST3.occurrenceLoop i).trace ⊆ U},
    ∀ i, (ST3.occurrenceLoop (b i).val).trace =
      closureExtension e '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop i).trace}

abbrev CutRecord := DecoratedPalmPoint × QuantumPair ×
  (Bool → SphereClosureMap) × (Bool → ST3.LoopCollection)

def CutRecord.Valid (γ : ℝ) (r : CutRecord) : Prop :=
  ActualPair γ (forgetPalm r.1) r.2.1 r.2.2.1 ∧
  InteriorDecoration r.1.2.1 (r.2.2.2 false)
    (sideDomain r.1.2.2.1 r.1.2.2.2) (r.2.2.1 false) ∧
  InteriorDecoration r.1.2.1 (r.2.2.2 true)
    (sideDomain r.1.2.2.1 (!r.1.2.2.2)) (r.2.2.1 true)

def decoratedPairLaw (μ : Measure QuantumPair) (ν : Measure ST3.LoopCollection) :
    Measure (QuantumPair × (Bool → ST3.LoopCollection)) :=
  μ.prod (Measure.pi (fun _ : Bool => ν))

/-- Joint pushforward identities express independence, including uniform
relative phase and both interior CLEs. No disintegration on a null area is used. -/
def CutIdentity (γ C : ℝ) (P : Measure ST2.State)
    (ν νdisk : Measure ST3.LoopCollection) : Prop :=
  ∃ J : Measure CutRecord,
    J.map Prod.fst = decoratedLoopPalm P ν ∧
    J.map (fun r => (r.2.1, r.2.2.2)) = decoratedPairLaw (quantumPairLaw γ C) νdisk ∧
    (∀ᵐ r ∂J, r.Valid γ) ∧
    AEMeasurable Prod.fst J ∧ AEMeasurable (fun r => (r.2.1, r.2.2.2)) J

def CriticalCutIdentity : Prop :=
  CutIdentity 2 criticalPalmConstant (ST2.Pcrit : Measure ST2.State)
    (ST3.cle4Law : Measure ST3.LoopCollection)
    (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)

/-- Scale the actual field by (log A)/2 and both finite measures by A,sqrt A. -/
def scaleDisk (A : ℝ) (d : S04.DiskState) : S04.DiskState :=
  (shift d.1 (Real.log A / 2),
    S04.finiteVersion (ENNReal.ofReal A • (d.2.1 : Measure ℂ)),
    S04.finiteVersion (ENNReal.ofReal (Real.sqrt A) • (d.2.2 : Measure ℂ)))

def scalePair (A : ℝ) (p : QuantumPair) : QuantumPair :=
  ((Real.sqrt A * p.1.1, A * p.1.2),
    (scaleDisk A p.2.1.1, scaleDisk A p.2.1.2), p.2.2)

def AllAreaClass : Prop :=
  ∀ w w', PositiveScaleDensity w → PositiveScaleDensity w' →
    (scaleMixture w scalePair (quantumPairLaw 2 criticalPalmConstant)).AbsolutelyContinuous
      (scaleMixture w' scalePair (quantumPairLaw 2 criticalPalmConstant)) ∧
    (scaleMixture w' scalePair (quantumPairLaw 2 criticalPalmConstant)).AbsolutelyContinuous
      (scaleMixture w scalePair (quantumPairLaw 2 criticalPalmConstant))

/-- Area is retained as an explicit mark because ST2.State has unit mass.
The physical area is A times its area coordinate, and each disk is shifted
by (log A)/2. The same sphere, loop and closure charts are retained. -/
def ScaledCutIdentity : Prop :=
  ∀ w, PositiveScaleDensity w → ∃ J : Measure (ℝ × CutRecord),
    J.map (fun x => (x.1, x.2.1)) =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity w).prod criticalDecoratedPalm ∧
    J.map (fun x => scalePair x.1 x.2.2.1) =
      scaleMixture w scalePair (quantumPairLaw 2 criticalPalmConstant) ∧
    ∀ᵐ x ∂J, 0 < x.1 ∧ x.2.Valid 2

example (e : SphereClosureMap) : closureExtension e 0 = e ⟨0, by simp⟩ := by
  simp [closureExtension]
example (p : QuantumPair) : (scalePair 1 p).1 = p.1 := by simp [scalePair]
example (p : QuantumPair) (A : ℝ) : (scalePair A p).2.2 = p.2.2 := rfl

end CriticalFK.S08
