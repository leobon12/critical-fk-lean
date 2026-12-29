import CriticalFK.I01StatementsActual9
import CriticalFK.I01StatementsOrdinaryProposals

/-! P568: interfaces separating the reference estimate, field comparison,
private coins, and deterministic finite exhaustion. No estimate is a data field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P568
open I01

abbrev FieldPair := PlaneField × S10.AuxiliaryField
abbrev Coins := S15.GridCode → ℝ
abbrev Record := FieldPair × (S15.GridCode → Bool)
abbrev Profile := ℤ → S15.LocalPair shellWindow → ℝ≥0∞

def coinLaw : Measure Coins := Measure.infinitePi (fun _ => S10.phaseLaw)

def fieldLaw {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) : Measure FieldPair :=
  (ordinaryFieldLaw x).map (ordinaryFields x)

def zoom (c : S15.GridCode) (F : FieldPair) : S15.LocalPair shellWindow :=
  S15.zoomPair shellWindow (actualShell c).center (actualShell c).radius
    ((actualShell c).label * Real.log 2) F.1 F.2

def prototype (F : FieldPair) : S15.LocalPair shellWindow :=
  S15.zoomPair shellWindow prototypeShell.center prototypeShell.radius 0 F.1 F.2

def safe (c : S15.GridCode) : Prop :=
  MarkFree (Metric.closedBall (actualShell c).center
    (shellGeometry.enlargement * (actualShell c).radius))

def actualRecord {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (y : ShellSystem Ω) (ω : OrdinaryProposalSample Ω) : Record :=
  (ordinaryFields x ω.1, fun c => decide (safe c ∧ ω ∈ y.success x c))

def coinRecord (Ψ : Profile) (p : FieldPair × Coins) : Record :=
  (p.1, fun c => decide (safe c ∧
    ENNReal.ofReal (p.2 c) < min (Ψ (actualShell c).label (zoom c p.1)) 1))

def modelLaw (μ : Measure FieldPair) (Ψ : Profile) : Measure Record :=
  (μ.prod coinLaw).map (coinRecord Ψ)

def gaugeLaw (R : ℝ) : Measure FieldPair :=
  (S15.exteriorGauge R).map (fun ω => (S15.gaugeField ω, ω.2))

def referenceFailure (Ψ : Profile) (i : ℤ) : ℝ≥0∞ :=
  ∫⁻ f, (1 - Ψ i f) ∂S15.prototypePairLaw shellWindow 5

def LocalChance {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (y : ShellSystem Ω) (Ψ : Profile) : Prop :=
  ∀ c, safe c → ∀ᵐ ω ∂ordinaryFieldLaw x,
    y.chance x c (ordinaryFields x ω) = Ψ (actualShell c).label (zoom c (ordinaryFields x ω))

/-- The reference proof uses a larger band than the original metric band:
the probability test reads radii 3/4 through 4. Its holes fit inside the
actual holes, and its outer circles are outside every allowed recipe. -/
def wideGeometry : S15.ShellGeometry := ⟨3/4, 4, 1/4, 5, 1/100, 2, 30, 0⟩

structure Parameters where
  stride : ℕ
  delay : ℕ
  height : ℝ
  density : ℝ
  rate : ℝ

def Parameters.Valid (p : Parameters) : Prop :=
  0 < p.stride ∧ 0 < p.height ∧ 0 < p.density ∧ 0 < p.rate

def candidate (p : Parameters) (c : S15.GridCode) : Prop :=
  p.stride ∣ c.1 ∧ 0 ≤ (actualShell c).label ∧
    (actualShell c).radius ≤ Real.exp (-(p.rate / 2) * (actualShell c).label)

def aligned (p : Parameters) (c : S15.GridCode) : Set FieldPair :=
  {F | candidate p c ∧
    S15.Aligned wideGeometry (fun z r => quantumCircle F.1 z r) p.height (actualShell c) ∧
    ∀ d, candidate p d → (actualShell d).label = (actualShell c).label →
      d.1 + p.stride * p.delay < c.1 →
      (S15.enlargedDisk shellGeometry (actualShell d) ∩
        S15.enlargedDisk shellGeometry (actualShell c)).Nonempty →
      ¬ S15.Aligned wideGeometry (fun z r => quantumCircle F.1 z r) p.height (actualShell d)}

def admissible (p : Parameters) (N : ℕ) (c : S15.GridCode) : Prop :=
  (N : ℤ) ≤ (actualShell c).label ∧ (actualShell c).label ≤ 2 * N ∧
    0 < (actualShell c).radius ∧ (actualShell c).radius ≤ Real.exp (-p.rate * N) ∧ safe c

def multiplicity (p : Parameters) : ℕ :=
  (p.delay + 1) * (⌊2 * (shellGeometry.enlargement / shellGeometry.gridMesh)⌋₊ + 1) ^ 2

/-- Finite witnesses make this a countable union of events, despite the
universal quantifier over the points of K. The geometric predicate for any
fixed finite subset is deterministic. -/
def covered (p : Parameters) (K : Set ℂ) (N : ℕ) (v : Record) : Prop :=
  ∃ S : Finset S15.GridCode,
    (∀ c ∈ S, admissible p N c ∧ v.1 ∈ aligned p c ∧ v.2 c = true) ∧
    ∀ z ∈ K, p.density * N ≤
      ((S.filter (fun c => z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ)

def bad (p : Parameters) (K : Set ℂ) (N : ℕ) : Set Record :=
  {v | ¬ covered p K N v}

def Lawful (p : Parameters) : Prop :=
  (∀ c, MeasurableSet (aligned p c)) ∧
  (∀ (F : FieldPair) (S : Finset S15.GridCode), (∀ c ∈ S, F ∈ aligned p c) →
    S15.OverlapAtMost shellGeometry (multiplicity p) (S.image actualShell)) ∧
  (∀ c (r : S18.Recipe),
    r.Supported (Metric.closedBall 0 (shellGeometry.inner - shellGeometry.clearance))
      (Metric.ball 0 2) → ∀ F ∈ aligned p c,
        S16.changedFields (r.placed (actualShell c)) F ∈ aligned p c) ∧
  ∀ K N, MeasurableSet (bad p K N)

def localRead (W : Window) (v : FieldPair × Coins) : S15.LocalPair W × Coins :=
  (S16.localFields W v.1, v.2)

/-- A fixed mark-free observation window works for all sufficiently large N.
The candidate cutoff shrinks with the label, including every coarser shadow. -/
def Local (p : Parameters) : Prop :=
  ∀ Ψ : Profile, (∀ i, Measurable (Ψ i)) → ∀ K : Set ℂ, MarkFree K →
    ∃ (W : Window) (R : ℝ), 0 < R ∧ K ⊆ points W ∧
      MarkFree (closure (points W)) ∧ closure (points W) ⊆ Metric.ball 0 R ∧
      ∃ B : ℕ → Set (S15.LocalPair W × Coins), (∀ N, MeasurableSet (B N)) ∧
        ∀ᶠ N : ℕ in atTop,
          coinRecord Ψ ⁻¹' bad p K N = localRead W ⁻¹' B N

def LocalAC (μ : Measure FieldPair) : Prop :=
  ∀ (W : Window) (R : ℝ), 0 < R → MarkFree (closure (points W)) →
    closure (points W) ⊆ Metric.ball 0 R →
      μ.map (S16.localFields W) ≪ S15.prototypePairLaw W R

theorem wideGeometry_valid : wideGeometry.Valid := by
  norm_num [wideGeometry, S15.ShellGeometry.Valid]

theorem wideGeometry_mesh :
    wideGeometry.gridMesh ≤ wideGeometry.inner - wideGeometry.clearance := by
  norm_num [wideGeometry]

theorem likely_local {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    {y : ShellSystem Ω} {α q : ℝ} (h : y.Likely x α q) :
    ∃ Ψ : Profile, (∀ i, Measurable (Ψ i)) ∧ LocalChance x y Ψ ∧
      ∀ᶠ N : ℕ in atTop, ∃ G : Finset ℤ, S15.GoodLabels α N G ∧ ∀ i ∈ G,
        ∫⁻ ω, (1 - Ψ i (prototype (ordinaryFields x ω))) ∂ordinaryFieldLaw x ≤
          ENNReal.ofReal q := by
  obtain ⟨_, Ψ, hm, he, hg⟩ := h
  exact ⟨Ψ, hm, he, hg⟩

end CriticalFK.P568
