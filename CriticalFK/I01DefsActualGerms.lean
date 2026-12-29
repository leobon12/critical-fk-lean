import CriticalFK.I01DefsActualSupport
import CriticalFK.I01DefsRawBuffers
import CriticalFK.S15DefsRealizations
import CriticalFK.S15StatementsBirth

/-! The germ data of L8.2 for the actual experiments (task I02), pp.144--145.
An arbitrary sample space has no rotation, and the extracted spheres are pinned at three marks. Therefore the
fields, the finite maps and the comparison charts are read on ONE canonical sample space, with an independent
affine gauge of full support ("unpinned embedding"). Rotations act there on fields and charts together. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

abbrev SphereMap := C(ST1.Sphere, ST1.Sphere)

/-- Both fields, all comparison charts (reference coordinate → uniformized sphere), all finite maps with tapes. -/
abbrev GermSample (M : Type) := (PlaneField × S10.AuxiliaryField) × (ℕ → SphereMap) × (ℕ → M)

/-- z ↦ a z + b, old coordinate → new coordinate. -/
abbrev AffineGauge := ℂ × ℂ

def affineGaugeLaw : Measure AffineGauge := S15.planarGauge.prod S15.planarGauge

/-- The inverse z ↦ (z - b)/a on the sphere, new → old; the identity if a = 0. -/
def affineInverse (g : AffineGauge) : SphereMap :=
  if h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ p, f p = ST2.fractional 1 (-g.2) 0 g.1 p
  then ⟨h.choose, h.choose.continuous⟩ else ContinuousMap.id _

/-- h ∘ g⁻¹ + 2 log|(g⁻¹)'| and J ∘ g⁻¹. -/
def affineFields (g : AffineGauge) (F : PlaneField × S10.AuxiliaryField) :
    PlaneField × S10.AuxiliaryField :=
  (shift (MoT.S03F1.comp ⊤ (fun z => (z - g.2) / g.1) F.1) (2 * Real.log ‖g.1⁻¹‖),
    S10.scalarPullback ⊤ ⊤ (fun z => (z - g.2) / g.1) (S10.localField ⊤ F.2))

/-- The change of the embedding. The maps are unchanged. Guard: a = 0 (a null set of gauges). -/
def regauge {M : Type} (g : AffineGauge) (s : GermSample M) : GermSample M :=
  if g.1 = 0 then s else
    (affineFields g s.1, (fun j => (s.2.1 j).comp (affineInverse g)), s.2.2)

/-- z ↦ x + e^{iθ}(z - x). -/
def rotationGauge (x : ℂ) (θ : ℝ) : AffineGauge :=
  (Complex.exp (θ * Complex.I), x - Complex.exp (θ * Complex.I) * x)

/-- z ↦ a (z - x): the point x becomes the origin. -/
def recentering (a x : ℂ) : AffineGauge := (a, -(a * x))

/-- Law in the free embedding: the pinned sample and an independent gauge. -/
def gaugedLaw {M : Type} [MeasurableSpace M] (μ : Measure (GermSample M)) : Measure (GermSample M) :=
  (μ.prod affineGaugeLaw).map (fun p => regauge p.2 p.1)

/-- The buffered families in reference coordinates, mapped to the uniformized spheres. The area is multiplied
by the unit, so the values are extremal lengths DIVIDED by the unit. The charts are HOMEOMORPHISMS here (the
family of another map is empty): for an arbitrary continuous map of the sphere the profiles need not be Borel
functions, and `L8_2_similarity_actual` could not be applied. -/
def germArray {M : Type} (unit : ℕ → ℝ) (s : GermSample M) :
    S12.VariationalArray (fun _ : ℕ => ST1.Sphere) where
  area j := ENNReal.ofReal (unit j) • S15.roundArea
  family j q k := {γ | ∃ h : ST1.Sphere ≃ₜ ST1.Sphere, (∀ p, s.2.1 j p = h p) ∧
    (tests q k).Accepts (S12.curveRead ((⟨h.symm, h.symm.continuous⟩ : C(ST1.Sphere,ST1.Sphere)).comp γ))}

/-- The owner's record at the actual gauged law, fields, profiles, supports and rotations. -/
def germDataOf {M : Type} [MeasurableSpace M] (μ : Measure (GermSample M)) (unit : ℕ → ℝ) :
    S15.GermData (GermSample M) :=
  S15.variationalGermData (gaugedLaw μ) (fun s => s.1) (germArray unit) testSupport
    (fun x θ => regauge (rotationGauge x θ))

/-- Raw pair experiment in the coordinates of its placements; J is drawn from the fixed conditional
kernel given the surface and the loops, so it cannot encode the finite maps. -/
def rawGermLaw {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Measure (GermSample PalmSample) :=
  x.primary.law.bind (fun ω => (fieldCompanionKernel (x.sphere ω).1.1).map (fun w =>
    ((x.realField ω, w.1), (fun j => ⟨primaryCoordinate x.primary ω j,
      (primaryCoordinate x.primary ω j).continuous⟩), fun j => x.primary.finite j ω)))

/-- Exact-area experiment in the coordinates of its placements (before the three-mark normalization). -/
def exactGermLaw {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) :
    Measure (GermSample (Σ k : ℕ, FiniteSample k)) :=
  x.law.bind (fun ω => (fieldCompanionKernel (x.limit ω).1).map (fun w =>
    ((ST2.localField 2 (x.limit ω).1.1.1, w.1), (fun j => ⟨x.coordinate ω j,
      (x.coordinate ω j).continuous⟩), fun j => ⟨x.index j, x.finite j ω⟩)))

/-- A property of BOTH actual germ experiments: the raw one in arbitrary extracted units (needed for P8.3)
and the exact-area one in unit one (needed for P8.5). -/
def ForActualGerms (P : ∀ (M : Type) [MeasurableSpace M], Measure (GermSample M) → (ℕ → ℝ) → Prop) : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
    ∀ unit : ℕ → ℝ, (∀ j, 0 < unit j) → HasRawELLimits x unit → P PalmSample (rawGermLaw x) unit) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), IsEarlySpatialExtraction x T →
    P (Σ k : ℕ, FiniteSample k) (exactGermLaw x) (fun _ => 1))

/-- The birth disks of a comparison record are sides of actual whole O walls of the auxiliary field. -/
def BirthDisksAreWalls {Ω D E L V : Type} [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace V]
    (d : S15.GermData Ω) (b : S15.FreshKernelComparison Ω D E L V) : Prop :=
  ∀ x n, ∀ᵐ p ∂b.pairLaw x n, ∀ i birth, b.birth p.1 i = some birth →
    birth.kind = S11.BirthKind.positive → ∃ (W : S10.Wall) (side : Side),
      S10.Occurs (S10.walls false (d.fields p.1).2) W ∧ pt '' b.disk p.1 i = W.side side

/-- Raw units that respect all fixed backward offsets, p.145 ("b_{j-i} ≥ b_j"): at each offset the measured
annulus of a raw extraction at the smaller perimeter has quantile at least the unit. -/
def OffsetBarrier {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ε : ℝ) (unit : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω'), IsRawChartExtraction y ∧
    (∀ j, y.primary.scale j = x.primary.scale j / 2 ^ i) ∧
    ∀ᶠ j in atTop, unit j ≤ (rawPrototype y).quantile ε j

@[simp] theorem regauge_zero {M : Type} (b : ℂ) (s : GermSample M) : regauge (0, b) s = s := by
  simp [regauge]

@[simp] theorem germDataOf_law {M : Type} [MeasurableSpace M] (μ : Measure (GermSample M)) (unit : ℕ → ℝ) :
    (germDataOf μ unit).law = gaugedLaw μ := rfl

end CriticalFK.I01
