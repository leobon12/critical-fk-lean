import IGBlueprint.Fields
import SupercriticalLQGUniqueness.Frozen.IsStrongLQGMetric
import SupercriticalLQGUniqueness.Frozen.IsLFPPExponent
import SupercriticalConformalCovariance.Frozen.ConfPullbackField

/-! P02 interfaces. The field/window conventions are definitionally those of ST2.
All distance codes have the compact-open Borel sigma algebra. Internal distances
are extended nonnegative reals, including on disconnected open sets. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P02

abbrev DGMetric := LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric
abbrev Distance (U : Window) := C(U × U, ℝ≥0∞)
instance (U : Window) : MeasurableSpace (Distance U) := borel (Distance U)
instance (U : Window) : BorelSpace (Distance U) := ⟨rfl⟩
abbrev MetricRule := (U : Window) → Fld U → Distance U

def IsCriticalDG (ξ : Ioi (0 : ℝ)) (D : DGMetric) : Prop :=
  SupercriticalLQGUniqueness.IsLFPPExponent ξ 2 ∧
  SupercriticalLQGUniqueness.IsStrongLQGMetric ξ 2 D

/-- Observe exactly the field modulo constants, using its mean-zero tests. -/
def moduloConstants (U : Window) (h : Fld U) :
    {φ : Test U // (∫ z : ℂ, φ z) = 0} → ℝ := fun φ => h φ.1

def disk (z : ℂ) (r : ℝ) : Window := ⟨Metric.ball z r, Metric.isOpen_ball⟩

/-- Definition 2.1, with no assumption about the distribution of the actual height.
Reference laws may use any normalization of the whole-plane GFF. -/
def LocallyAC {Ω : Type} [MeasurableSpace Ω] (O : Window)
    (P : Measure Ω) (h : Ω → Fld O) : Prop :=
  Measurable h ∧ ∀ z ∈ (O : Set ℂ), ∃ r : ℝ, 0 < r ∧
    Metric.closedBall z r ⊆ (O : Set ℂ) ∧
    ∃ μ : Measure LQGMetric.DistC, IsProbabilityMeasure μ ∧
      LQGMetric.IsWholePlaneGFF id μ ∧
      P.map (fun ω => moduloConstants (disk z r) (restrictField (disk z r) (h ω))) ≪
        μ.map (fun g => moduloConstants (disk z r) (LQGMetric.restrictTo (disk z r) g))

/-- Length is the supremum over all finite ordered partitions, as in ST2. -/
def curveLength {U : Window} (d : Distance U) (p : C(unitInterval, U)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → unitInterval) (_ : Monotone t) (_ : t 0 = 0) (_ : t n = 1),
    ∑ i ∈ Finset.range n, d (p (t i), p (t (i + 1)))

def internalDistance {U : Window} (d : Distance U) (A : Set U) (x y : U) : ℝ≥0∞ :=
  ⨅ (p : C(unitInterval, U)) (_ : p 0 = x) (_ : p 1 = y)
    (_ : ∀ t, p t ∈ A), curveLength d p

/-- Length metrics with the prescribed topology; finiteness is only asserted on
connected domains. Local minimizers need not stay inside the smaller neighborhood. -/
structure IsLocalLengthMetric {U : Window} (d : Distance U) : Prop where
  metric : SupercriticalLQGUniqueness.IsExtMetric d
  topology : ∀ A : Set U, IsOpen A ↔
    ∀ x ∈ A, ∃ ε : ℝ≥0∞, 0 < ε ∧ {y | d (x, y) < ε} ⊆ A
  finite : IsConnected (U : Set ℂ) → ∀ x y : U, d (x, y) < ∞
  length : ∀ x y : U, internalDistance d univ x y = d (x, y)
  local_geodesic : ∀ x : U, ∃ V : Set U, IsOpen V ∧ x ∈ V ∧
    ∀ y ∈ V, ∀ z ∈ V, ∃ p : C(unitInterval, U),
      p 0 = y ∧ p 1 = z ∧ curveLength d p = d (y, z) ∧ d (y, z) < ∞

abbrev RationalDisk := ℚ × ℚ × ℚ
def diskCenter (r : RationalDisk) : ℂ := (r.1 : ℝ) + (r.2.1 : ℝ) * Complex.I
def diskWindow (r : RationalDisk) : Window := disk (diskCenter r) (r.2.2 : ℝ)

def LocalStep (M : MetricRule) {U : Window} (h : Fld U) (x y : U) (a : ℝ≥0∞) : Prop :=
  ∃ r : RationalDisk, 0 < r.2.2 ∧
    Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ) ∧
    ∃ u v : diskWindow r, u.1 = x.1 ∧ v.1 = y.1 ∧
      a = M (diskWindow r) (restrictField (diskWindow r) h) (u, v)

/-- Same finite-chain convention as ST2.intrinsicDistance. -/
def chainDistance (M : MetricRule) {U : Window} (h : Fld U) (x y : U) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (v : ℕ → U) (a : ℕ → ℝ≥0∞)
    (_ : v 0 = x) (_ : v n = y) (_ : ∀ i < n, LocalStep M h (v i) (v (i + 1)) (a i)),
      ∑ i ∈ Finset.range n, a i

/-- Weighted length via lower sums. For a continuous positive weight this is
integration against arc length, including for nonrectifiable curves. -/
def weightedLength {U : Window} (ξ : ℝ) (f : ℂ → ℝ) (d : Distance U)
    (p : C(unitInterval, U)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → unitInterval) (_ : Monotone t) (_ : t 0 = 0) (_ : t n = 1),
    ∑ i ∈ Finset.range n,
      (⨅ s ∈ Icc (t i) (t (i + 1)), ENNReal.ofReal (Real.exp (ξ * f (p s)))) *
        d (p (t i), p (t (i + 1)))

def weylDistance {U : Window} (ξ : ℝ) (f : ℂ → ℝ) (d : Distance U)
    (x y : U) : ℝ≥0∞ :=
  ⨅ (p : C(unitInterval, U)) (_ : p 0 = x) (_ : p 1 = y), weightedLength ξ f d p

/-- Each prescribed similarity, with a possibly map-dependent exceptional set. -/
def FixedSimilarityCovariance (M : MetricRule) : Prop :=
  ∀ (U V : Window) (a b : ℂ), a ≠ 0 →
    ∀ (hs : SupercriticalConformalCovariance.IsConformalBijection (fun z => a * z + b) U V),
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → Fld V), LocallyAC V P h → ∀ᵐ ω ∂P, ∀ x y : U,
        M U (SupercriticalConformalCovariance.confPullbackField 2 hs (h ω)) (x, y) =
          M V (h ω) (⟨a * x + b, hs.2.mapsTo x.2⟩, ⟨a * y + b, hs.2.mapsTo y.2⟩)

/-- L2.10's universal measurable versions, with the normalization fixed by D.
Overlap compatibility means internalization, not equality of ambient distances. -/
structure LocalMetricSystem (ξ : Ioi (0 : ℝ)) (D : DGMetric) (M : MetricRule) : Prop where
  measurable : ∀ U, Measurable (M U)
  similarity : FixedSimilarityCovariance M
  homogeneous : ∀ U (h : Fld U) (c : ℝ) (x y : U),
    M U (shift h c) (x, y) = ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * M U h (x, y)
  reference : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P → ∀ U : Window,
      ∀ᵐ ω ∂P, ∀ x y : U,
        M U (LQGMetric.restrictTo U (h ω)) (x, y) = (D (h ω)).internal U (x, y)
  local_length : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U), LocallyAC U P h →
      ∀ᵐ ω ∂P, IsLocalLengthMetric (M U (h ω))
  restriction : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : Window) (hVU : (V : Set ℂ) ⊆ U) (h : Ω → Fld U), LocallyAC U P h →
      ∀ᵐ ω ∂P, ∀ x y : V,
        internalDistance (M U (h ω)) {z | z.1 ∈ (V : Set ℂ)}
          ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = M V (restrictField V (h ω)) (x, y)
  pasting : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U), LocallyAC U P h →
      ∀ᵐ ω ∂P, ∀ x y : U, M U (h ω) (x, y) = chainDistance M (h ω) x y
  weyl : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U), LocallyAC U P h →
      ∀ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ∀ᵐ ω ∂P, ∀ x y : U,
        M U (h ω + regular U f) (x, y) = weylDistance (ξ : ℝ) f (M U (h ω)) x y
  /-- One conull event for all subwindows at once: the version on every subwindow is recovered from the countably
  many rational disks in it. -/
  simultaneous_pasting : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U), LocallyAC U P h →
      ∀ᵐ ω ∂P, ∀ V : Window, (V : Set ℂ) ⊆ U → ∀ x y : V,
        M V (restrictField V (h ω)) (x, y) = chainDistance M (restrictField V (h ω)) x y

/-- Inverse coordinate convention: φ sends new coordinates U to old coordinates V.
The null event may depend on φ. It never depends on the endpoints. -/
def FixedConformalCovariance (M : MetricRule) : Prop :=
  ∀ (U V : Window) (φ : ℂ → ℂ)
    (hφ : SupercriticalConformalCovariance.IsConformalBijection φ U V),
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → Fld V), LocallyAC V P h → ∀ᵐ ω ∂P, ∀ x y : U,
        M U (SupercriticalConformalCovariance.confPullbackField 2 hφ (h ω)) (x, y) =
          M V (h ω) (⟨φ x, hφ.2.mapsTo x.2⟩, ⟨φ y, hφ.2.mapsTo y.2⟩)

/-- Endpoint input: both directions of topology, on the whole plane. -/
def HasEuclideanTopology (d : SupercriticalLQGUniqueness.LSCMetric) : Prop :=
  ∀ A : Set ℂ, IsOpen A ↔ ∀ x ∈ A,
    ∃ ε : ℝ≥0∞, 0 < ε ∧ {y | d.1 (x, y) < ε} ⊆ A

end CriticalFK.P02
