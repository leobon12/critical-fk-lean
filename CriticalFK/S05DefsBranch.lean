import CriticalFK.S05Defs
import IGBlueprint.Chordal

/-! Symmetric principal-value branch. The ordinary legal-force SLE kernel
cannot be used at κ−6 < −2. We instead specify BES² by its Laplace transition
semigroup, give its excursions independent fair signs, and take the symmetric
principal-value integral. Every selector is total. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

abbrev RadialPath := C(ℝ≥0, ℝ)

def radialPast (t : ℝ≥0) : MeasurableSpace RadialPath :=
  MeasurableSpace.comap (fun w (s : ℝ≥0) => w (min s t)) inferInstance

/-- BESQ of dimension δ, started at zero. The bounded Laplace tests determine
the transition kernel; there is no regularity or existence assertion hidden
in the choice of `squaredBessel`. -/
def IsSquaredBessel (δ : ℝ) (P : Measure RadialPath) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, w 0 = 0 ∧ ∀ t, 0 ≤ w t) ∧
  ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set RadialPath, MeasurableSet[radialPast s] A →
  ∀ q : ℝ, 0 ≤ q →
    (∫ w in A, Real.exp (-q * w t) ∂P) =
    ∫ w in A, (1 + 2 * q * ((t : ℝ) - s)) ^ (-δ / 2) *
      Real.exp (-q * w s / (1 + 2 * q * ((t : ℝ) - s))) ∂P

def squaredBessel (δ : ℝ) : Measure RadialPath :=
  if h : ∃ P, IsSquaredBessel δ P then h.choose else 0

/-- The least rational index in an excursion. This does not order excursions
chronologically (there is no first excursion after zero). -/
def sameExcursion (w : RadialPath) (s t : ℝ≥0) : Prop :=
  ∀ u ∈ Icc (min s t) (max s t), 0 < w u

def rationalTime (n : ℕ) : ℝ≥0 :=
  Real.toNNReal ((Encodable.decode (α := ℚ) n).getD 0 : ℝ)

def excursionIndex (w : RadialPath) (t : ℝ≥0) : ℕ :=
  if h : ∃ n, sameExcursion w (rationalTime n) t then Nat.find h else 0

def fairSigns : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ =>
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

abbrev BranchSample := RadialPath × (ℕ → Bool)

def branchSampleLaw (κ : ℝ) : Measure BranchSample :=
  (squaredBessel (3 - 8 / κ)).prod fairSigns

def signedGap (b : BranchSample) (t : ℝ≥0) : ℝ :=
  (if b.2 (excursionIndex b.1 t) then 1 else -1) * Real.sqrt (b.1 t)

def pvApprox (b : BranchSample) (ε : ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u in Ioc (0 : ℝ) t,
    if ε < |signedGap b u.toNNReal| then (signedGap b u.toNNReal)⁻¹ else 0

def pvIntegral (b : BranchSample) (t : ℝ≥0) : ℝ :=
  limUnder (𝓝[>] 0) fun ε : ℝ => pvApprox b ε t

def branchForce (κ : ℝ) (b : BranchSample) (t : ℝ≥0) : ℝ :=
  -2 / Real.sqrt κ * pvIntegral b t

def branchDriver (κ : ℝ) (b : BranchSample) (t : ℝ≥0) : ℝ :=
  branchForce κ b t + Real.sqrt κ * signedGap b t

def fullTrace (κ : ℝ) (b : BranchSample) : ℝ≥0 → ℂ :=
  if h : ∃ η : ℝ≥0 → ℂ, Continuous η ∧
      InteractingSLE.IsGeneratingTrace (branchDriver κ b) ⊤ η then h.choose
  else fun _ => 0

/-- Occupation normalization for Bessel local time; its deterministic scale
has no effect on the trunk as an unparametrized curve. Quantum time is separate. -/
def localTime (κ : ℝ) (b : BranchSample) (t : ℝ≥0) : ℝ :=
  limUnder (𝓝[>] 0) fun ε : ℝ =>
    ε ^ (-(3 - 8 / κ)) * (volume {u : ℝ | u ∈ Ioc 0 (t : ℝ) ∧
      |signedGap b u.toNNReal| < ε}).toReal

def inverseLocalTime (κ : ℝ) (b : BranchSample) (s : ℝ≥0) : ℝ≥0 :=
  sInf {t : ℝ≥0 | (s : ℝ) < localTime κ b t}

def trunkTrace (κ : ℝ) (b : BranchSample) (s : ℝ≥0) : ℂ :=
  fullTrace κ b (inverseLocalTime κ b s)

def excursionStart (w : RadialPath) (t : ℝ≥0) : ℝ≥0 :=
  sSup {s | s ≤ t ∧ w s = 0}
def excursionEnd (w : RadialPath) (t : ℝ≥0) : ℝ≥0 :=
  sInf {s | t ≤ s ∧ w s = 0}

def excursionInterval (b : BranchSample) (n : ℕ) : Option (ℝ≥0 × ℝ≥0) :=
  let t := rationalTime n
  if 0 < b.1 t ∧ excursionIndex b.1 t = n then
    some (excursionStart b.1 t, excursionEnd b.1 t) else none

def branchGeometry (κ : ℝ) (b : BranchSample) : Geometry where
  full := fullTrace κ b
  trunk := trunkTrace κ b
  driver := branchDriver κ b
  force := branchForce κ b
  clock := fun t => (localTime κ b t).toNNReal
  complete := inverseLocalTime κ b
  excursion := excursionInterval b

def branchLaw (κ : ℝ) : Measure Geometry :=
  (branchSampleLaw κ).map (branchGeometry κ)

def IsLoopTour (η : ℝ≥0 → ℂ) (s t : ℝ≥0) : Prop :=
  s < t ∧ η s = η t ∧ InjOn η (Ico s t)

def ZeroGap (g : Geometry) (t : ℝ≥0) : Prop := g.driver t = g.force t

/-- Geometric natural past, before any independent field is adjoined. -/
def geometricPast (t : ℝ≥0) : MeasurableSpace Geometry :=
  MeasurableSpace.comap (fun g =>
    (fun s : ℝ≥0 => (g.full (min s t), g.driver (min s t), g.force (min s t))))
    inferInstance

example (δ : ℝ) (h : ¬ ∃ P, IsSquaredBessel δ P) : squaredBessel δ = 0 := by
  simp [squaredBessel, h]

example (κ : ℝ) (b : BranchSample) (t : ℝ≥0) :
    branchDriver κ b t - branchForce κ b t = Real.sqrt κ * signedGap b t := by
  simp [branchDriver]

example (w : RadialPath) (s t : ℝ≥0) : sameExcursion w s t ↔ sameExcursion w t s := by
  simp [sameExcursion, min_comm, max_comm]

end CriticalFK.S05
