import CriticalFK.S11DefsComparison
import CriticalFK.S11DefsPools
import CriticalFK.S07DefsSigned
import CriticalFK.S04DefsCharts

/-! Actual joint input for the local comparison. Canonical callers are
computed from S10, their quantum disks are S04 objects, and full branches
are S07.branchInField. The law clauses below specify INDIVIDUAL birth
marginals only; they contain no finite-pattern or local-equality conclusion. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

abbrev CallerIndex := ℕ × Bool × List ℕ
def callerIndex (n : ℕ) : CallerIndex := (Encodable.decode n).getD (0, false, [])

/-- The chart is a point of C(closed disk, sphere). It is not an arbitrary map
of the plane: a law on ℂ → ℂ with the product sigma-algebra never gives almost
surely continuous maps. Its values are in the SPHERE: one side of the root wall
contains the pole, and no planar chart maps the disk onto that caller. With either
older type `ComparisonLaw` had no solution. -/
structure QuantumChart where
  disk : S04.DiskState
  chart : C(S07.ClosedDisk, Sph)

instance : MeasurableSpace QuantumChart := observed fun q : QuantumChart =>
  (q.disk, q.chart)

/-- Radial retraction of the plane to the closed unit disk. -/
def closedRetraction (z : ℂ) : S07.ClosedDisk :=
  ⟨((max 1 ‖z‖)⁻¹ : ℝ) • z, by
    have h : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

lemma closedRetraction_of_mem (z : S07.ClosedDisk) : closedRetraction z = z := by
  have h : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  apply Subtype.ext
  simp [closedRetraction, max_eq_left h]

/-- The chart as a total continuous map; only its values on the closed disk count. -/
def QuantumChart.embed (q : QuantumChart) (z : ℂ) : Sph := q.chart (closedRetraction z)

/-- The same map read on the sphere of the chart (the pole is not used). -/
def QuantumChart.sphereMap (q : QuantumChart) : SphereMap := fun x => q.embed (value x)

/-- Finite coordinate of the chart; it is meaningful off `q.poles`. -/
def QuantumChart.coord (q : QuantumChart) (z : ℂ) : ℂ := value (q.embed z)

/-- Points of the disk which the chart sends to infinity (at most one). -/
def QuantumChart.poles (q : QuantumChart) : Set ℂ := {z | z ∈ IGBlueprint.D ∧ q.embed z = pole}

/-- The inverse on the image of the closed disk (total by a choice elsewhere). -/
def QuantumChart.inverse (q : QuantumChart) : Sph → ℂ :=
  Function.invFunOn q.embed (closure IGBlueprint.D)

/-- The distribution k has no part concentrated at z₀: it vanishes on tests which
are cut off at scale ε around z₀. This holds for every field of regularity H^(-s),
s < 1, at every point, and it fails for each nonzero combination of derivatives of
the point mass at z₀. -/
def NoPointPart (k : Fld dWin) (z₀ : ℂ) : Prop :=
  ∀ (φ : Test dWin) (χ : ℂ → ℝ), smooth χ → HasCompactSupport χ →
    Tendsto (fun ε : ℝ => k (asTest dWin (fun z => χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z)))
      (𝓝[>] 0) (𝓝 0)

/-- k is the field h read in the chart, with a·log|derivative| added. The covariance
is asserted off the preimage of the pole, where the coordinate is finite; the value
across that point is then determined by `NoPointPart`. No planar identity is asserted
at the pole. -/
def QuantumChart.Pulls (q : QuantumChart) (a : ℝ) {U : Window} (h : Fld U)
    (k : Fld dWin) : Prop :=
  PullAdd q.coord (fun z => a * Real.log ‖deriv q.coord z‖) h
    (restrictField (win (IGBlueprint.D \ q.poles)) k) ∧
  ∀ z₀ ∈ q.poles, NoPointPart k z₀

def QuantumChart.pull (q : QuantumChart) (a : ℝ) {U : Window} (h : Fld U) : Fld dWin :=
  Classical.epsilon (q.Pulls a h)

structure ComparisonBase where
  scalar : ExtensionArray
  liouville : ℕ → PlaneField
  roots : ℕ → ℕ
  quantum : ℕ → ℕ → QuantumChart

instance : MeasurableSpace ComparisonBase := observed fun b : ComparisonBase =>
  (b.scalar, b.liouville, b.roots, b.quantum)

def slotCaller (d : DepthReader) (b : ComparisonBase) (s n : ℕ) : UnroutedCaller :=
  let i := callerIndex n
  callerFrom d (b.scalar s) (b.roots s) i.1
    (if i.2.1 then Side.left else Side.right) i.2.2

def SlotCandidate (d : DepthReader) (b : ComparisonBase) (s n : ℕ) : Prop :=
  CanonicalCaller d (b.scalar s) (b.roots s) (slotCaller d b s n)

def SameCaller (C D : UnroutedCaller) : Prop :=
  C.node.domain = D.node.domain ∧ C.node.mean = D.node.mean ∧
    C.kind = D.kind ∧ C.interiorSide = D.interiorSide

/-- Least-address representative prevents duplicate encodings of ONE caller
from being assigned independent fresh sources within the same extension. -/
def Present (d : DepthReader) (b : ComparisonBase) (s n : ℕ) : Prop :=
  SlotCandidate d b s n ∧ ∀ m < n, SlotCandidate d b s m →
    ¬ SameCaller (slotCaller d b s m) (slotCaller d b s n)

def unitScalar (d : DepthReader) (b : ComparisonBase) (s n : ℕ) : Fld dWin :=
  (b.quantum s n).pull 0 (slotCaller d b s n).node.field

/-- The chart is a uniformization of the caller as a domain of the sphere: R is
the caller, with the pole added if the caller surrounds infinity. It extends to an
injective map of the closed disk, and the disk is the Liouville field in the chart. -/
def ValidQuantumChart (d : DepthReader) (b : ComparisonBase) (s n : ℕ) : Prop :=
  let C := slotCaller d b s n
  let Q := b.quantum s n
  (∃ R : Set Sph, pt ⁻¹' R = points C.node.domain ∧ IsUniformization Q.sphereMap disc R) ∧
  InjOn Q.embed (closure IGBlueprint.D) ∧
  Q.Pulls 2 (b.liouville s) (S05.unitField 2 Q.disk)

/-- Perimeter and real datum. The chart does NOT belong here: the Liouville
field is independent of the scalar walls, so conditionally on the domain (which
the chart shows) its trace on the rim is a Gaussian field with half the
covariance of the disk, and the conditional law of the disk is singular to
`criticalDisk`. -/
abbrev CallerMetadata := ℝ × ℝ
def callerMetadata (d : DepthReader) (b : ComparisonBase) (s n : ℕ) : CallerMetadata :=
  (((b.quantum s n).disk.2.2 univ).toReal,
    (slotCaller d b s n).node.mean * S10.heightGap)

/-- Individual marginal of one caller, as the Palm formula of P5.7 gives it.
First clause: given perimeter and datum, the normalized disk has a law which is
absolutely continuous to the critical disk. Second clause: given these, the disk
AND the chart, the scalar filling is absolutely continuous to the fresh Gaussian
filling with the datum as rim value. Absolute continuity and not equality: the
address n of a slot is read from the position of the walls, and the event
`Present d b s n` biases the law of its disk; p. 102 transfers almost-sure
path facts only. No conditioning on the other copies' pasts occurs. The readings are
almost everywhere measurable: `Measure.map` of another map is zero, and `0 ≪ ν` says
nothing. -/
def CallerBirthMarginal (d : DepthReader) (P : Measure ComparisonBase) (s n : ℕ) : Prop :=
  let M := P.restrict {b | Present d b s n}
  AEMeasurable (fun b => callerMetadata d b s n) M ∧
  AEMeasurable (fun b => unitScalar d b s n) M ∧
  M.map (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) ≪
    (M.map (fun b => callerMetadata d b s n)).bind (fun m =>
      (S04.criticalDisk m.1).map (fun D => (m, D))) ∧
  M.map (fun b => ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n)) ≪
    (M.map (fun b => (callerMetadata d b s n, b.quantum s n))).bind (fun x =>
      (gffLaw dWin (fun _ => x.1.2)).map (fun z => (x, z)))

/-- General valid marked-surface/wall input used when no single sphere law
packages all callers. Every clause is a law/coordinate specification;
L6.10–C6.15 conclusions are absent. Palm windows are finite before this law
is normalized, and their countable exhaustion is covered by quantification. -/
def ComparisonLaw (d : DepthReader) (K : Set ℂ) (U : Window)
    (p q : Sph) (P : Measure ComparisonBase) : Prop :=
  IsProbabilityMeasure P ∧ Buffered K U p q ∧
  (∃ κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray,
    ConditionalMarginals U κ ∧ P.map ComparisonBase.scalar =
      (S10.auxiliaryLaw.map (S10.localField U)).bind κ) ∧
  (∀ᵐ b ∂P, (∀ s, RingSeparates (b.scalar s) (b.roots s) p q) ∧
    (∀ s, restrictField U (b.liouville s) = restrictField U (b.liouville 0)) ∧
    ∀ s n, Present d b s n → ValidQuantumChart d b s n) ∧
  ∀ s n, CallerBirthMarginal d P s n

abbrev CallerEndpoints := ℂ × (ℕ → ℂ)
abbrev EndpointArray := ℕ → ℕ → CallerEndpoints
abbrev ComparisonSample := ComparisonBase × EndpointArray

def callerEndpointLaw (b : ComparisonBase) (s n : ℕ) : Measure CallerEndpoints :=
  let ν : Measure ℂ := (b.quantum s n).disk.2.2
  (seedLaw 0 ν).prod (densePoolLaw 0 ν)

/-- Exact product marginals in each extension, conditional on the FULL base
array. Repeated references to a target are references to the same slot. -/
def FreshEndpointCoupling (P : Measure ComparisonBase) (Q : Measure ComparisonSample) : Prop :=
  Q.map Prod.fst = P ∧
  ∀ s, Q.map (fun w => (w.1, w.2 s)) =
    P.bind (fun b => (Measure.infinitePi (callerEndpointLaw b s)).map (fun e => (b, e)))

def sourcePoint (w : ComparisonSample) (s n : ℕ) : Sph :=
  (w.1.quantum s n).embed (w.2 s n).1
def targetPoint (w : ComparisonSample) (s n j : ℕ) : Sph :=
  (w.1.quantum s n).embed ((w.2 s n).2 j)

/-- The caller as a domain of the sphere (with the pole if it surrounds it). -/
def callerRegion (w : ComparisonSample) (s n : ℕ) : Set Sph :=
  (w.1.quantum s n).embed '' IGBlueprint.D

/-- Half-plane chart of the caller from its source to the rim point y. -/
def callerChart (w : ComparisonSample) (s n : ℕ) (y : Sph) : SphereMap :=
  (w.1.quantum s n).sphereMap ∘
    S10.chordChart dWin (pt (w.2 s n).1) (pt ((w.1.quantum s n).inverse y))

def fullBranch (d : DepthReader) (w : ComparisonSample) (s n : ℕ) (y : ℂ) : S07.CriticalBranch :=
  S07.branchInField (((w.1.quantum s n).disk, (w.2 s n).1), y)
    ((slotCaller d w.1 s n).node.mean * S10.heightGap) (unitScalar d w.1 s n)

def fanPortion (d : DepthReader) (w : ComparisonSample) (s n : ℕ) (y : Sph) : DirectedPortion :=
  let q := w.1.quantum s n
  let C := slotCaller d w.1 s n
  (S10.branch dWin C.node.mean (pt (w.2 s n).1)
    (pt (q.inverse y)) (unitScalar d w.1 s n)).map q.sphereMap

def localBoundaryMeasure (w : ComparisonSample) (s n : ℕ) (V : Window) : Measure Sph :=
  (((w.1.quantum s n).disk.2.2 : Measure ℂ).map
    (w.1.quantum s n).embed).restrict (onSphere V)

/-- W lies between V and U with a margin on both sides ("buffers may be chosen from
countable bases with strict margins", p. 101). -/
def Margin (V W U : Window) : Prop :=
  closure (points V) ⊆ points W ∧ closure (points W) ⊆ points U

/-- Finitely many source choices for the callers which are not inside the margin window
W; one common source and target pool for equal callers inside the common field.
Repair: the callers inside U which come near its edge belong to no
finite list, so the first clause now speaks of all callers which cross W, not only of
those which cross U. -/
def LocallyCoupledEndpoints (d : DepthReader) (w : ComparisonSample)
    (K : Set ℂ) (V U : Window) : Prop :=
  (∃ W : Window, Margin V W U ∧ ∃ choices : Finset Sph, ∀ s n, Present d w.1 s n →
    CrossingCaller (slotCaller d w.1 s n) K (points W) →
    sourcePoint w s n ∈ onSphere V → sourcePoint w s n ∈ choices) ∧
  (∀ s n t m, Present d w.1 s n → Present d w.1 t m →
    InternalCaller (slotCaller d w.1 s n) (points U) →
    SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 t m) →
      sourcePoint w s n = sourcePoint w t m ∧
      range (targetPoint w s n) = range (targetPoint w t m))

example (w : ComparisonSample) (s n : ℕ) :
    sourcePoint w s n = (w.1.quantum s n).embed (w.2 s n).1 := rfl

lemma QuantumChart.continuous_embed (q : QuantumChart) : Continuous q.embed := by
  refine q.chart.continuous.comp (Continuous.subtype_mk ?_ _)
  exact (Continuous.inv₀ (continuous_const.max continuous_norm) fun z =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

lemma QuantumChart.inverse_embed (q : QuantumChart)
    (h : InjOn q.embed (closure IGBlueprint.D)) {z : ℂ} (hz : z ∈ closure IGBlueprint.D) :
    q.inverse (q.embed z) = z :=
  h (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)

end CriticalFK.S11
