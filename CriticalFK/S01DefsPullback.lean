import CriticalFK.S01DefsDisintegration

/-! General smooth round-sphere pullbacks. These operate on ST2's Sobolev spaces;
they do not introduce another sphere or Sobolev realization. The two stereographic
charts make the smoothness and convergence assertions completely explicit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

def inversion (x : ST2.Sphere) : ST2.Sphere := ST2.fractional 0 1 1 0 x
def chartPoint (i : Bool) (z : ℂ) : ST2.Sphere := if i then inversion (pt z) else pt z
def chartPole (i : Bool) : ST2.Sphere := if i then pt 0 else pole
def chartCoordinate (i : Bool) (x : ST2.Sphere) : ℂ :=
  (if i then inversion x else x).elim 0 id
def chartIndex (x : ST2.Sphere) : Bool := decide (x = pole)

def chartRead (f : ST2.Sphere → ST2.Sphere) (i j : Bool) (z : ℂ) : ℂ :=
  chartCoordinate j (f (chartPoint i z))
def chartDomain (f : ST2.Sphere → ST2.Sphere) (i j : Bool) : Set ℂ :=
  {z | f (chartPoint i z) ≠ chartPole j}

def SmoothSphereFunction (g : ST2.Sphere → ℝ) : Prop :=
  Continuous g ∧ ∀ i : Bool, ContDiff ℝ (⊤ : ℕ∞) (fun z => g (chartPoint i z))
def SmoothSphereMap (f : ST2.Sphere → ST2.Sphere) : Prop :=
  Continuous f ∧ ∀ i j : Bool,
    ContDiffOn ℝ (⊤ : ℕ∞) (chartRead f i j) (chartDomain f i j)

def roundJacobian (f : ST2.Sphere → ST2.Sphere) (x : ST2.Sphere) : ℝ :=
  let i := chartIndex x
  let j := chartIndex (f x)
  let z := chartCoordinate i x
  ST2.ground (chartRead f i j z) / ST2.ground z *
    LinearMap.det (fderiv ℝ (chartRead f i j) z).toLinearMap

def SmoothPositiveDiffeomorphism (f : ST2.Sphere ≃ₜ ST2.Sphere) : Prop :=
  SmoothSphereMap f ∧ SmoothSphereMap f.symm ∧ ∀ x, 0 < roundJacobian f x

/-- Compact C∞ convergence in all valid chart overlaps, for maps AND inverses. -/
def SmoothMapConvergence (f : ℕ → ST2.Sphere → ST2.Sphere)
    (g : ST2.Sphere → ST2.Sphere) : Prop :=
  ∀ i j : Bool, ∀ K : Set ℂ, IsCompact K → K ⊆ chartDomain g i j →
    (∀ᶠ n in atTop, K ⊆ chartDomain (f n) i j) ∧
    ∀ m : ℕ, TendstoUniformlyOn
      (fun n => iteratedFDeriv ℝ m (chartRead (f n) i j))
      (iteratedFDeriv ℝ m (chartRead g i j)) atTop K

def SmoothDiffeomorphismConvergence (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere)
    (g : ST2.Sphere ≃ₜ ST2.Sphere) : Prop :=
  SmoothMapConvergence (fun n => f n) g ∧
  SmoothMapConvergence (fun n => (f n).symm) g.symm

def sphereFunctionJet (g : ST2.Sphere → ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (ST2.ground z) * g (pt z),
    fderiv ℝ (fun w => g (pt w)) z 1, fderiv ℝ (fun w => g (pt w)) z Complex.I]
def sphereFunctionJetLp (g : ST2.Sphere → ℝ) : ST2.JetSpace :=
  if h : MemLp (sphereFunctionJet g) 2 volume then h.toLp (sphereFunctionJet g) else 0
def sphereHOne (g : ST2.Sphere → ℝ) : ST2.HOne :=
  if h : sphereFunctionJetLp g ∈ ST2.hOneSubmodule then ⟨sphereFunctionJetLp g, h⟩ else 0

/-- The inverse Jacobian is part of the test pushforward. -/
def TestTransportSpec (f : ST2.Sphere ≃ₜ ST2.Sphere)
    (T : ST2.HOne →L[ℝ] ST2.HOne) : Prop :=
  ∀ g : ST2.Sphere → ℝ, SmoothSphereFunction g →
    T (sphereHOne g) = sphereHOne (fun x => g (f.symm x) * roundJacobian f.symm x)
def testTransport (f : ST2.Sphere ≃ₜ ST2.Sphere) : ST2.HOne →L[ℝ] ST2.HOne :=
  Classical.epsilon (TestTransportSpec f)
def scalarPullback (f : ST2.Sphere ≃ₜ ST2.Sphere) (H : ST2.HMinusOne) : ST2.HMinusOne :=
  H.comp (testTransport f)
def sphereRegular (g : ST2.Sphere → ℝ) : ST2.HMinusOne :=
  ST2.scalarize 0 (regular ⊤ (fun z => g (pt z)))
def chargedPullback (q : ℝ) (f : ST2.Sphere ≃ₜ ST2.Sphere)
    (H : ST2.HMinusOne) : ST2.HMinusOne :=
  scalarPullback f H + sphereRegular (fun x => q / 2 * Real.log (roundJacobian f x))

abbrev SmoothDiffeomorphism := {f : ST2.Sphere ≃ₜ ST2.Sphere // SmoothPositiveDiffeomorphism f}

/-- Evaluation sigma algebra including all chart derivatives, for maps and inverses.
On this compact smooth manifold this is the usual C∞ Borel sigma algebra. -/
instance : MeasurableSpace SmoothDiffeomorphism :=
  (⨆ x : ST2.Sphere, MeasurableSpace.comap (fun f : SmoothDiffeomorphism => f.val x)
    (borel ST2.Sphere)) ⊔
  (⨆ (b : Bool) (i : Bool) (j : Bool) (m : ℕ) (z : ℂ), MeasurableSpace.comap
    (fun f : SmoothDiffeomorphism => iteratedFDeriv ℝ m
      (chartRead (if b then f.val.symm else f.val) i j) z) (borel _))

example (z : ℂ) : chartPoint false z = pt z := rfl
example : chartPoint true 0 = pole := by simp [chartPoint, inversion, ST2.fractional, pt]
example (f : ST2.Sphere ≃ₜ ST2.Sphere) (H : ST2.HMinusOne) (v : ST2.HOne) :
    scalarPullback f H v = H (testTransport f v) := rfl

end CriticalFK.S01
